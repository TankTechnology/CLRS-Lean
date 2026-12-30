#!/usr/bin/env python3
"""Exercise the entire Lean experiment catalog in Chromium at the supplied book URL."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from urllib.parse import parse_qs, urlsplit

from playwright.sync_api import sync_playwright

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.check_experiments import EVIDENCE, SAMPLES, catalog, commands, relations, source_for, validate_replays
from scripts.check_literate_config import canonical_sections
from scripts.experiment_pages import book_route, provenance
from scripts.proof_contracts import section_id


def visit(page, url):
    response = page.goto(url, wait_until='load')
    assert response and response.status == 200, (url, response and response.status)
    assert page.url == url, (url, page.url)


def fits(page):
    overflow = page.evaluate('document.documentElement.scrollWidth - innerWidth')
    assert overflow <= 1, (page.url, 'horizontal overflow', overflow)


def links(locator):
    return locator.evaluate_all('nodes => nodes.map(a => a.href).sort()')


def check_catalog(page, base, rows, labs, javascript):
    visit(page, base)
    page.wait_for_load_state('networkidle')
    assert page.locator('h1').inner_text() == 'Algorithm experiments'
    tools = page.locator('.tools')
    assert tools.is_visible() == javascript

    def matches(ids):
        expected = sorted(base + key + '/' for key in ids)
        observed = links(page.locator('.catalog li:visible a'))
        assert observed == expected, ('filtered links', observed, expected)
        if javascript:
            suffix = 'match' if len(expected) == 1 else 'matches'
            assert tools.locator('output').inner_text() == f'{len(expected)} {suffix}'
        fits(page)

    all_keys = [row['id'] for row in rows]
    matches(all_keys)
    if javascript:
        search = tools.get_by_role('searchbox')
        mode = tools.get_by_role('combobox')
        mode.select_option('replay')
        matches(labs)
        search.fill(' DiJkStRa ')
        matches(['dijkstra'])
        search.fill('§9.3')
        matches(['select'])
        search.fill('kmp')
        matches(['kmp'])
        search.fill('absent algorithm')
        matches([])
        assert not page.locator('.group:visible').count()
        search.clear()
        mode.select_option('cost')
        matches(row['id'] for row in rows if row['cost'])
        mode.select_option('all')
        matches(all_keys)


def check_evidence(page, row, decls, section_url, related, command, root):
    assert page.locator('main h1').inner_text() == row['title']
    assert links(page.locator('a.read')) == [section_url]
    expected = [row[key] for key in ('conditions', 'unit', 'exclusions') if row[key]]
    assert page.locator('.evidence dd:visible').all_text_contents() == expected
    names = list(dict.fromkeys(row[k] for k in ('run', 'correctness', 'cost') if row[k]))
    names.extend(r['declaration'] for r in related if r['declaration'] not in names)
    assert page.locator('summary code').all_text_contents() == names
    peers = sorted(root + key + '/' for r in related if r['role'] == 'Agreement'
                   for key in r['entries'].split() if key != row['id'])
    assert links(page.locator('.evidence details a')) == peers
    assert page.locator('.local').count() == int(bool(command))
    if command:
        page.locator('.local summary').click()
        text = page.locator('.local pre code').text_content()
        assert text.endswith(' | lake env lean --run ' + command[0])
        assert command[1] in text
        fits(page)
        page.locator('.local summary').click()
    for i, name in enumerate(names):
        details = page.locator('.evidence details').nth(i)
        details.locator('summary').click()
        code = details.locator('pre code')
        assert code.is_visible() and code.text_content() == source_for(decls[name]), name
        fits(page)
    return len(names)


def check_frame(frame, data):
    assert frame.locator('h3:visible').text_content() == data['label']
    assert frame.locator('p:visible').text_content() == data['note']
    assert frame.locator('li:visible').all_text_contents() == data['cells']


def check_case(sample, case):
    assert sample.is_visible()
    assert sample.locator('.input:visible').text_content() == 'Input ' + case['input']
    assert sample.locator('.result:visible').text_content() == 'Result ' + case['output']
    m = case['metric']
    bound = 'Proved exact count' if m['exact'] else 'Proved upper bound'
    assert sample.locator('.analysis div:visible').all_text_contents() == [
        f"Measured{m['count']:,}{m['unit']}", f"{bound}{m['limit']:,}{m['formula']}"]
    assert sample.locator('.frame').count() == len(case['frames'])


def check_replay(page, lab, javascript, screenshot=None):
    chooser = page.get_by_label('Replay input')
    assert chooser.is_visible() == javascript
    assert page.locator('.lead').text_content() == lab['question']
    assert page.locator('aside').text_content() == 'What to watch ' + lab['invariant']
    assert page.locator('.sample').count() == len(lab['cases'])
    assert page.locator('#example option').all_text_contents() == [c['name'] for c in lab['cases']]
    for index, case in enumerate(lab['cases'], 1):
        sample = page.locator(f'#case-{index}')
        frames = case['frames']
        controls = sample.locator('.controls')
        if javascript:
            chooser.select_option(str(index))
            assert page.locator('.sample:visible').count() == 1
        else:
            assert sample.locator('.sample-name:visible').text_content() == case['name']
        check_case(sample, case)
        assert controls.is_visible() == (javascript and len(frames) > 1)
        for step, frame in enumerate(frames, 1):
            if javascript:
                if step > 1:
                    controls.get_by_role('button', name='Next step').click()
                assert sample.locator('.frame:visible').count() == 1
                assert controls.locator('output').inner_text() == f'{step} / {len(frames)}'
                assert controls.locator('[data-move="-1"]').is_disabled() == (step == 1)
                assert controls.locator('[data-move="1"]').is_disabled() == (step == len(frames))
            node = sample.locator('.frame').nth(step - 1)
            check_frame(node, frame)
            if lab['id'] in ('dijkstra', 'bellman-ford', 'johnson'):
                graph = node.locator('svg.network:visible')
                n = graph.locator('circle').count()
                assert n >= 2 and graph.locator('path.edge').count() > 0
                assert graph.locator('.distance').all_text_contents() == frame['cells'][-n:]
            fits(page)
            if screenshot and index == 1 and step == min(2, len(frames)):
                node.scroll_into_view_if_needed()
                page.screenshot(path=screenshot)
        if not javascript:
            continue
        if len(frames) > 1:
            controls.get_by_role('button', name='Previous step').click()
            check_frame(sample.locator('.frame:visible'), frames[-2])
            controls.get_by_role('slider').press('End')
        query = parse_qs(urlsplit(page.url).query)
        assert query.get('case') == [str(index)] and query.get('step') == [str(len(frames))], page.url
        page.reload(wait_until='load')
        assert chooser.input_value() == str(index)
        check_case(sample, case)
        check_frame(sample.locator('.frame:visible'), frames[-1])


def check_book(page, base, rows, labs, modules):
    """Book pages offer links only. Experiment payloads belong on the linked pages."""
    routes = {f'CLRSLean/FourthEdition/Chapter_{i:02}/': [] for i in range(1, 36)}
    for row in rows:
        if row['id'] in labs:
            section = book_route(modules[row['section']])
            chapter = section.rstrip('/').rsplit('/', 1)[0] + '/'
            url = base + 'experiments/' + row['id'] + '/'
            routes.setdefault(section, []).append(url)
            routes[chapter].append(url)
    for route, expected in routes.items():
        visit(page, base + route)
        assert links(page.locator('main a.clrs-replay:visible')) == sorted(expected), route
        assert not page.locator('script[src*="clrs-experiments"], .experiment .sample, .frames .frame').count(), route
        assert not page.evaluate(r"""performance.getEntriesByType('resource').some(r =>
            /\/(?:clrs-experiments\.(?:css|js)|replays\.json)(?:[?#]|$)/.test(r.name))"""), route


def run(base, browser_path, screenshots=None):
    base = base.rstrip('/') + '/'
    root = base + 'experiments/'
    rows = catalog()
    records = json.loads(SAMPLES.read_text(encoding='utf-8'))
    validate_replays(records, rows)
    labs = {r['id']: r for r in records}
    decls = json.loads(EVIDENCE.read_text(encoding='utf-8'))
    modules = {section_id(m): m for m in canonical_sections()}
    evidence = relations(rows)
    inputs = commands(rows)
    if screenshots:
        screenshots.mkdir(parents=True, exist_ok=True)
    with sync_playwright() as pw:
        browser = pw.chromium.launch(headless=True, executable_path=browser_path)
        for width, height, javascript in [(1440, 1000, True), (390, 844, True), (390, 844, False)]:
            context = browser.new_context(viewport={'width': width, 'height': height},
                                          java_script_enabled=javascript, has_touch=width < 500)
            page = context.new_page()
            page.set_default_timeout(6000)
            page.set_default_navigation_timeout(60000)
            errors = []
            page.on('pageerror', lambda exc: errors.append(str(exc)))
            proofs = 0
            mode = f'{width}px' if javascript else 'no-js'
            try:
                check_catalog(page, root, rows, labs, javascript)
                if screenshots:
                    page.screenshot(path=screenshots / f'catalog-{mode}.png')
                for row in rows:
                    key = row['id']
                    visit(page, root + key + '/')
                    related = [r for r in evidence if key in r['entries'].split()]
                    proofs += check_evidence(page, row, decls, base + book_route(modules[row['section']]),
                                             related, inputs.get(key), root)
                    if key in labs:
                        assert page.locator('.provenance').text_content() == provenance(related)
                        capture = screenshots and key in ('select', 'dijkstra', 'dictionary', 'kmeans',
                                                          'kmp', 'hungarian', 'floyd-warshall', 'strassen')
                        shot = screenshots / f'{key}-{mode}.png' if capture else None
                        check_replay(page, labs[key], javascript, shot)
                    else:
                        assert not page.locator('.sample, .experiment').count()
                if width == 1440:
                    check_book(page, base, rows, labs, modules)
                assert not errors, errors
                cases = sum(len(lab['cases']) for lab in records)
                print(f'{width}px, JavaScript={javascript}: catalog + {len(rows)} pages, '
                      f'{proofs} source excerpts, {len(labs)} replays, {cases} cases passed.', flush=True)
            except Exception:
                print(f'Failed at {width}px, JavaScript={javascript}, {page.url}', file=sys.stderr)
                if screenshots and not page.is_closed():
                    page.screenshot(path=screenshots / f'failure-{mode}.png')
                raise
            finally:
                context.close()
        browser.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base-url', required=True)
    parser.add_argument('--browser', help='Path to an installed Chromium or Chrome executable')
    parser.add_argument('--screenshots', type=Path, help='Save representative viewport captures')
    args = parser.parse_args()
    run(args.base_url, args.browser, args.screenshots)
