#!/usr/bin/env python3
"""Exercise the book in Chromium against a local preview or public base URL.

Requires Playwright and Chromium. Set --browser to use a system installation.
"""
import argparse
from pathlib import Path
from urllib.parse import parse_qs, urlsplit
from playwright.sync_api import Page, sync_playwright


def check_reading_requests(page: Page) -> None:
    """Opening a book page must not fetch whole-book search or hover tables."""
    costly = page.evaluate(r"""performance.getEntriesByType('resource')
        .map(r => new URL(r.name).pathname)
        .filter(p => /\/(?:xref\.json|-verso-docs\.json|searchIndex\.js)$/.test(p))""")
    assert not costly, (page.url, costly)


def check_hover(page: Page) -> None:
    token = page.locator('main .code-box [data-verso-hover]').first
    assert not token.evaluate('t => Boolean(t._tippy)')
    assert not page.evaluate('Boolean(window.tippy || window.Popper || window.marked)')
    token.hover()
    popup = page.locator('.tippy-box[data-state="visible"] .hover-info')
    popup.wait_for(state='visible')
    assert popup.inner_text().strip() and 'unavailable' not in popup.inner_text()
    assert page.evaluate('Boolean(window.tippy && window.Popper && window.marked)')
    assert page.evaluate('performance.getEntriesByType("resource").some(r => r.name.includes("/-clrs-hover/"))')
    page.keyboard.press('Escape')
    popup.wait_for(state='hidden')
    page.mouse.move(0, 0)
    # The definition link itself now carries the token. Keyboard focus must
    # still open its documentation and the reader must keep the same source.
    ref = page.locator('main .code-box a.const.token[data-verso-hover]').first
    ref.scroll_into_view_if_needed()
    ref.focus()
    popup.wait_for(state='visible')
    assert popup.inner_text().strip() and 'unavailable' not in popup.inner_text()
    page.keyboard.press('Escape')
    popup.wait_for(state='hidden')
    box = ref.locator('xpath=ancestor::div[@class="code-box"][1]')
    source = box.locator(':scope > code.hl.lean.block').all_text_contents()
    box.locator('.clrs-code-expand').click()
    view = page.locator('dialog[open] .clrs-code-view')
    assert view.text_content() == ''.join(
        s if i == len(source) - 1 or s.endswith('\n') else s + '\n' for i, s in enumerate(source))
    assert view.locator('span.const.token').count()
    assert not view.locator('a, [data-binding], [data-verso-hover]').count()
    page.keyboard.press('Escape')
    pair = page.locator('main .code-box .punctuation[data-binding^="k:"]').first
    pair.hover()
    assert pair.evaluate("""token => {
        const group = token.closest('.code-box').querySelectorAll('.binding-hl');
        return group.length >= 2 && [...group].every(t => t.dataset.binding === token.dataset.binding);
    }""")
    page.mouse.move(0, 0)
    check_reading_requests(page)


def check_header(page: Page, *, javascript: bool = True) -> None:
    """Measure the inner field, since Verso can size it independently of its wrapper."""
    viewport = page.viewport_size
    selector = '#search-wrapper [role="searchbox"]' if javascript else '.clrs-search-fallback'
    field = page.locator('.title-bar > ' + selector)
    for width in (320, 390, 768, 769, 820, 1024, 1100, 1280, 1440, 1600, 1920):
        page.set_viewport_size({**viewport, 'width': width})
        where = f'{page.url} at {width}px, JavaScript={javascript}'
        assert field.is_visible(), f'{where}: hidden {selector}'
        metrics = field.evaluate("""field => {
            const box = field.getBoundingClientRect();
            const crumbs = Array.from(document.querySelectorAll('.title-bar .breadcrumbs li > *'))
                .map(element => element.getBoundingClientRect()).filter(rect => rect.width > 0);
            return {
                crumbs: crumbs.length,
                overlap: Math.max(0, ...crumbs.map(rect => rect.right - box.left)),
                overflow: Math.max(box.right, document.documentElement.scrollWidth) - innerWidth,
            };
        }""")
        assert metrics['crumbs'] and metrics['overlap'] <= 1 and metrics['overflow'] <= 1, (where, metrics)
    page.set_viewport_size(viewport)


def check_cover_links(page: Page, base: str, screenshots: Path | None = None) -> None:
    """Check the first screen before Playwright can scroll any link into view."""
    actions = page.locator('.clrs-book-cover .clrs-book-actions a')
    destinations = ['CLRSLean/FourthEdition/', 'experiments/', 'CLRSLean/Status/#proof-index']
    expected = [base + route for route in destinations]
    original = page.viewport_size
    try:
        for width, height in ((1440, 900), (1366, 768), (1280, 720), (1024, 768),
                              (390, 844), (375, 667), (320, 480)):
            page.set_viewport_size({'width': width, 'height': height})
            where = f'{page.url} at {width}x{height}'
            metrics = actions.evaluate_all("""links => {
                const reader = document.querySelector('main .content-wrapper > .code-content');
                const root = document.documentElement;
                return {
                    overflow: Math.max(root.scrollWidth - innerWidth, reader.scrollWidth - reader.clientWidth),
                    links: links.map(a => {
                        const b = a.getBoundingClientRect();
                        const hit = document.elementFromPoint(b.left + b.width/2, b.top + b.height/2);
                        return {
                            href: a.href, width: b.width, height: b.height,
                            inside: b.left >= 0 && b.right <= innerWidth && b.top >= 0 && b.bottom <= innerHeight,
                            reachable: hit?.closest('a') === a,
                        };
                    }),
                };
            }""")
            assert metrics['overflow'] <= 1, (where, metrics)
            assert [link['href'] for link in metrics['links']] == expected, (where, metrics)
            for link in metrics['links']:
                assert link['width'] >= 44 and link['height'] >= 44, (where, link)
                assert link['inside'] and link['reachable'], (where, link)
            if screenshots and width in (1440, 390):
                name = 'home-desktop.png' if width == 1440 else 'home-mobile.png'
                page.screenshot(path=str(screenshots / name))
    finally:
        page.set_viewport_size(original)


def check_resume(page: Page, base: str, url: str, screenshots: Path) -> None:
    reader = page.locator('main .content-wrapper > .code-content')
    page.wait_for_function("""() => document.querySelector('.page-toc a[aria-current="location"]')
        ?.hash === location.hash""")
    position = reader.evaluate('el => el.scrollTop')
    assert position > 0 and page.locator('.clrs-reading-progress').count() == 1
    page.goto(base)
    page.goto(url, wait_until='networkidle')
    resume = page.locator('.clrs-resume')
    assert resume.is_visible() and reader.evaluate('el => el.scrollTop') == 0
    page.screenshot(path=str(screenshots / 'resume-chapter.png'))
    resume.press('Enter')
    assert abs(reader.evaluate('el => el.scrollTop') - position) <= 2
    assert reader.evaluate('el => el === document.activeElement')


def check_proof_reader(page: Page, screenshots: Path) -> None:
    """A search destination must stay on the named proof until the reader acts."""
    assert page.locator(':target').evaluate('el => Math.abs(el.getBoundingClientRect().top) < 240')
    assert page.locator('#highlight-count').inner_text().startswith('1/')
    opener = page.locator('.code-box:has(:target) .clrs-code-expand')
    opener.click()
    dialog = page.locator('dialog.clrs-code-reader[open]')
    view = dialog.locator('.clrs-code-view')
    assert 'sumSqDist_eq_add_card_mul' in view.inner_text()
    assert not view.locator('[id]').count()
    wrap = dialog.locator('[data-action=wrap]')
    wrap.click()
    assert wrap.get_attribute('aria-pressed') == 'false'
    wrap.click()
    dialog.locator('[data-action=larger]').click()
    assert dialog.get_by_role('status').inner_text() == '110%'
    page.keyboard.press('Escape')
    dialog.wait_for(state='detached')
    assert opener.evaluate('el => el === document.activeElement')
    opener.click()
    dialog.locator('.clrs-code-footer summary').click()
    reference = dialog.get_by_role('link', name='CLRS.KMeans.mean', exact=True)
    assert reference.is_visible()
    page.screenshot(path=str(screenshots / 'code-reader.png'))
    reference.click()
    dialog.wait_for(state='detached')
    assert page.locator(':target').get_attribute('id') == 'CLRS___KMeans___mean'
    page.emulate_media(reduced_motion='reduce')
    page.locator('#highlight-current-count').click()
    assert page.locator('.text-search-results.focused').evaluate(
        'el => el.getBoundingClientRect().top >= 0 && el.getBoundingClientRect().bottom < innerHeight')
    page.emulate_media(reduced_motion='no-preference')


def check_categories(page: Page, base: str, requests: list[str], screenshots: Path) -> None:
    """Book browsing needs the title table alone. Proof filters keep real source links."""
    first_request = len(requests)
    page.goto(base + 'search/?type=chapter', wait_until='networkidle')
    count = page.locator('#search-page-count')
    field = page.locator('#search-page-input')
    category = page.locator('#clrs-search-type')
    items = page.locator('.search-page-list > li')
    for kind, total in (('chapter', 35), ('section', 136)):
        category.select_option(kind)
        page.locator(f'li[data-result-type="{kind}"]').nth(29).wait_for()
        assert count.inner_text() == f'{total} results'
    field.fill('johnson')
    items.filter(has_text='Johnson').first.wait_for()
    field.evaluate("""input => {
        input.value = "33.1";
        input.dispatchEvent(new Event("input", {bubbles: true}));
        if (document.querySelector('.search-page-list a')) throw Error('Stale search links');
    }""")
    page.get_by_text('1 result', exact=True).wait_for()
    assert items.count() == 1 and 'Clustering' in items.first.inner_text()
    assert '/Chapter_33/Section_33_1_' in items.first.locator('a').get_attribute('href')
    assert not [name for name in requests[first_request:] if name.startswith('clrs-')
                and name.endswith('.json') and not name.startswith('clrs-names.')], requests[first_request:]
    for kind, query in (('definition', 'kMeansCost'), ('theorem', 'pMergeSort_correct')):
        category.select_option(kind)
        field.fill(query)
        page.locator(f'li[data-result-type="{kind}"]').filter(has_text=query).first.wait_for()
        assert items.count() == page.locator(f'li[data-result-type="{kind}"]').count()
        assert parse_qs(urlsplit(page.url).query) == {'type': [kind], 'q': [query]}
    page.reload(wait_until='networkidle')
    assert category.input_value() == 'theorem' and field.input_value() == 'pMergeSort_correct'
    page.screenshot(path=str(screenshots / 'theorem-search.png'))
    # Hyphenated terms used to make one missing snippet hide the entire result list.
    field.fill('binary search')
    items.nth(29).wait_for()
    category.select_option('')
    field.fill('k-means')
    page.locator('.search-page-list .full-text').filter(has_text='K-Means').first.wait_for()
    assert not page.get_by_role('button', name='Retry search').count()


def run(base: str, browser_path: str | None, screenshots: Path) -> None:
    base = base.rstrip('/') + '/'
    screenshots.mkdir(parents=True, exist_ok=True)
    with sync_playwright() as pw:
        options = {'headless': True}
        if browser_path:
            options['executable_path'] = browser_path
        browser = pw.chromium.launch(**options)
        context = browser.new_context(viewport={'width': 1440, 'height': 1000})
        errors = []
        requests = []
        context.on('request', lambda request: requests.append(Path(urlsplit(request.url).path).name))
        context.on('page', lambda page: page.on('pageerror', lambda error: errors.append(str(error))))
        context.on('response', lambda response: errors.append(f'{response.status}: {response.url}')
                   if response.url.startswith(base) and response.status >= 400 else None)
        page = context.new_page()
        page.goto(base, wait_until='networkidle')
        assert 'CLRS-Lean' in page.title()
        cover = page.locator('.clrs-book-cover img')
        assert cover.is_visible() and cover.evaluate('(img) => img.complete && img.naturalWidth > 0')
        assert cover.get_attribute('width') and cover.get_attribute('height')
        check_reading_requests(page)
        for n in range(1, 36):
            link = page.locator(f'.module-tree a[title="CLRSLean.FourthEdition.Chapter_{n:02d}"]')
            assert link.count() == 1 and link.is_visible(), n
        check_cover_links(page, base, screenshots)
        page.get_by_role('link', name='Open the book').click()
        page.wait_for_load_state('networkidle')
        assert page.locator('main[data-clrs-book="contents"]').count() == 1
        assert page.locator('main a[href*="/Chapter_"]').count() >= 35
        page.goto(base + 'CLRSLean/Status/#proof-index', wait_until='networkidle')
        index = page.locator('#proof-index')
        assert index.locator('section[data-chapter]').count() == 34
        index.get_by_role('searchbox').fill('partitionOnArray_pivot')
        assert index.locator('li:visible').count() == 1
        index.locator('#claim-partition-pivot a').first.click()
        page.wait_for_load_state('networkidle')
        assert '/Chapter_07/Section_07_1_' in page.url and page.locator(':target').is_visible()
        for n in (3, 26, 33):
            url = base + f'CLRSLean/FourthEdition/Chapter_{n:02d}/'
            response = page.goto(url, wait_until='domcontentloaded')
            assert response.status == 200
            initial_headings = page.locator('main h1, main h2').all_text_contents()
            initial_open = page.locator('.module-tree details[open] > summary').all_text_contents()
            page.wait_for_load_state('networkidle')
            check_reading_requests(page)
            assert page.url == url
            assert initial_headings == page.locator('main h1, main h2').all_text_contents()
            assert initial_open == page.locator('.module-tree details[open] > summary').all_text_contents()
            assert page.locator('main h1').count() == 1
            assert page.locator('.clrs-book-pagination a[rel="next"]').count() == 1
            if n == 33:
                check_header(page)
            page.screenshot(path=str(screenshots / f'chapter-{n}-top.png'))
            contents = page.locator('.clrs-chapter-contents a')
            assert contents.count() >= 3
            contents.nth(1).click()
            assert '#clrs-inline-' in page.url
            target = page.url.split('#', 1)[1]
            assert page.locator(f'[id="{target}"]').is_visible()
            assert page.evaluate('id => { const e = document.getElementById(id); const r = e.getBoundingClientRect(); return r.top >= -5 && r.top < innerHeight; }', target)
            page.screenshot(path=str(screenshots / f'chapter-{n}-section.png'))
            if n == 26:
                check_hover(page)
            if n == 33:
                check_resume(page, base, url, screenshots)
        # Use the real search component and select a result with the keyboard.
        search = page.get_by_role('searchbox', name='Search', exact=True)
        results = page.get_by_role('listbox', name='Results')
        search.focus()
        page.wait_for_load_state('networkidle')
        assert not page.workers and not any(name.startswith(('clrs-core.', 'clrs-names.')) for name in requests)
        search.fill('variance decomposition')
        results.locator('.full-text').first.wait_for(state='visible', timeout=30000)
        assert len(page.workers) == 1 and not page.evaluate('Boolean(window.searchIndex)')
        assert not {'xref.json', 'searchIndex.js'}.intersection(requests)
        shards = sorted(name.split('.')[0] for name in requests if name.startswith('clrs-') and name.endswith('.json'))
        assert shards == ['clrs-64', 'clrs-76', 'clrs-core', 'clrs-names'], shards
        destination = results.locator('.full-text a').first.get_attribute('href')
        assert '?terms=' in destination
        assert results.locator('.clrs-all-results').is_visible()
        search.fill('johnson')
        results.locator('[role="option"]').nth(29).wait_for()
        search.press('ArrowUp')
        assert search.evaluate("""field => {
            const active = document.getElementById(field.getAttribute('aria-activedescendant'));
            return active?.matches('[aria-selected=true]') && active.getBoundingClientRect().bottom <=
                document.querySelector('#search-wrapper .more-results').getBoundingClientRect().top + 1;
        }""")
        search.fill('partition')
        search.press('Escape')
        results.wait_for(state='hidden')
        search.fill('pMergeSort_correct')
        results.locator('[role="option"]').filter(has_text='pMergeSort').first.wait_for(
            state='visible', timeout=30000)
        desktop = page.viewport_size
        page.set_viewport_size({'width': 320, 'height': 844})
        assert results.evaluate("""list => {
            const box = list.getBoundingClientRect();
            return box.width > 0 && box.left >= -1 && box.right <= innerWidth + 1;
        }"""), 'Search results extend outside the mobile viewport'
        page.set_viewport_size(desktop)
        search.press('ArrowDown')
        search.press('Enter')
        page.wait_for_load_state('networkidle')
        assert 'ParallelMergeSort' in page.url, page.url
        page.goto(destination, wait_until='networkidle')
        check_reading_requests(page)
        assert page.locator('main .text-search-results').count()
        assert not page.locator('.text-search-results .text-search-results').count()
        assert not page.evaluate('document.activeElement.matches("[role=searchbox]")')
        check_proof_reader(page, screenshots)
        page.locator('#highlight-close').click()
        assert not page.locator('main .text-search-results').count()
        search.fill('variance decomposition')
        results.locator('.clrs-all-results').click()
        page.wait_for_load_state('networkidle')
        assert urlsplit(page.url).path.endswith('/search/')
        page.locator('#search-page-results .full-text').first.wait_for(state='visible')
        assert page.locator('#search-page-results .full-text a').first.get_attribute('href') == destination
        standalone = page.locator('.search-page-host input')
        standalone.fill('johnson')
        more = page.get_by_role('button', name='Show more results')
        more.wait_for(state='visible')
        assert page.locator('.search-page-list > li').count() == 30
        more.click()
        page.locator('.search-page-list > li').nth(59).wait_for(state='visible')
        page.get_by_role('checkbox', name='Full-text').uncheck()
        page.locator('.search-page-list > .full-text').first.wait_for(state='detached')
        standalone.fill('')
        page.get_by_text('Type a query in the search box', exact=False).wait_for()
        assert not more.count()
        check_categories(page, base, requests, screenshots)
        fallback = context.new_page()
        fallback.add_init_script('window.Worker = undefined')
        fallback.goto(base, wait_until='networkidle')
        fallback.get_by_role('searchbox', name='Search', exact=True).fill('variance decomposition')
        fallback.locator('#cb1-listbox .full-text').first.wait_for(state='visible')
        assert not fallback.workers
        fallback.close()
        # Facade result lists must expose real definitions and complete proofs.
        potential = 'CLRSLean.FourthEdition.Chapter_16.Section_16_3_The_Potential_Method'
        potential_route = potential.replace('.', '/') + '/'
        for route, container in (
                (potential_route, 'main'),
                ('CLRSLean/FourthEdition/Chapter_16/', f'[data-module="{potential}"]')):
            page.goto(base + route, wait_until='networkidle')
            section = page.locator(container)
            implementation = section.locator('.clrs-implementation')
            assert implementation.is_visible()
            assert implementation.locator('.code-box').count() >= 5
            theorem = implementation.locator('[id$="--CLRS___Chapter17___potential_totalCost_eq_totalAmortized_sub_delta"]')
            assert theorem.count() == 1
            proof = theorem.locator('xpath=ancestor::div[contains(@class,"code-box")][1]')
            assert 'induction n with' in proof.text_content() and 'ring' in proof.text_content()
            guide = section.locator('a[title="Definition of `CLRS.Chapter17.potential_totalCost_eq_totalAmortized_sub_delta`"]')
            guide.first.click()
            assert page.url.split('#', 1)[1] == theorem.get_attribute('id')
            page.wait_for_function("e => e.innerText.includes('induction n with') && e.innerText.includes('ring')",
                                   arg=proof.element_handle())
            assert theorem.evaluate('(el) => { const r = el.getBoundingClientRect(); return r.top >= -5 && r.top < innerHeight; }')
        page.screenshot(path=str(screenshots / 'potential-method-proof.png'))
        page.goto(base + 'CLRSLean/FourthEdition/Chapter_35/', wait_until='networkidle')
        page.locator('.clrs-book-colophon').scroll_into_view_if_needed()
        page.wait_for_function('document.querySelector(".clrs-book-colophon img").naturalWidth > 0')
        assert page.locator('.clrs-book-pagination a[rel="next"]').count() == 0
        page.locator('.clrs-book-pagination a[rel="prev"]').click()
        page.wait_for_load_state('networkidle')
        assert '/Chapter_34/' in page.url
        # Chapter link/anchor navigation on a touch-sized screen, plus dark mode.
        mobile = context.new_page()
        mobile.set_viewport_size({'width': 390, 'height': 844})
        url = base + 'CLRSLean/FourthEdition/Chapter_26/'
        mobile.goto(url, wait_until='networkidle')
        assert mobile.evaluate('document.documentElement.scrollWidth <= innerWidth + 1')
        # Deferred token markup must preserve native text, links and declaration IDs.
        late = mobile.locator('.code-box:has([data-clrs-tokens])').last.element_handle()
        assert late is not None
        snapshot = '''box => [box.textContent, [...box.querySelectorAll('[id],a')].map(
            n => [n.id, n.getAttribute('href')])]'''
        original = late.evaluate(snapshot)
        late.scroll_into_view_if_needed()
        mobile.wait_for_function("box => !box.querySelector('[data-clrs-tokens]')", arg=late)
        assert late.evaluate(snapshot) == original
        assert late.query_selector('span.token')
        mobile.evaluate('window.scrollTo(0, 0)')
        mobile.locator('.hamburger').click()
        assert mobile.locator('.menu-toggle').is_checked()
        mobile.keyboard.press('Escape')
        assert not mobile.locator('.menu-toggle').is_checked()
        mobile.locator('.clrs-chapter-contents a').nth(2).click()
        assert '#clrs-inline-' in mobile.url
        mobile.screenshot(path=str(screenshots / 'chapter-26-mobile.png'))
        mobile.emulate_media(color_scheme='dark')
        mobile.evaluate('() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)))')
        mobile.screenshot(path=str(screenshots / 'chapter-26-dark.png'))
        mobile.set_viewport_size({'width': 320, 'height': 844})
        mobile.goto(destination, wait_until='networkidle')
        assert mobile.locator('#highlight-controls').evaluate("""el => {
            const box = el.getBoundingClientRect();
            return box.left >= 0 && box.right <= innerWidth && el.scrollWidth <= el.clientWidth;
        }""")
        mobile.locator('.code-box:has(:target) .clrs-code-expand').click()
        assert mobile.locator('.clrs-code-view').evaluate('el => el.scrollWidth <= el.clientWidth + 1')
        mobile.screenshot(path=str(screenshots / 'code-reader-mobile.png'))
        mobile.keyboard.press('Escape')
        # No script may be required to show chapters, section bodies or contents.
        offline = browser.new_context(java_script_enabled=False, viewport={'width': 390, 'height': 844})
        nojs = offline.new_page()
        nojs.goto(base, wait_until='load')
        assert nojs.locator('.clrs-book-cover img').is_visible()
        check_cover_links(nojs, base)
        nojs.goto(base + 'CLRSLean/FourthEdition/', wait_until='load')
        assert nojs.locator('main a[href*="/Chapter_"]').count() >= 35
        nojs.goto(url, wait_until='load')
        assert nojs.locator('.clrs-chapter-contents a').count() == 3
        assert nojs.locator('.clrs-inline-section').count() == 3
        deferred = nojs.locator('main .code-box [data-clrs-tokens]').last
        assert deferred.text_content().strip()
        assert nojs.locator('main .code-box span.const[id]').last.text_content().strip()
        nojs.locator('.hamburger').click()
        assert nojs.locator('.module-tree a[title="CLRSLean.FourthEdition.Chapter_35"]').is_visible()
        nojs.goto(base + potential_route, wait_until='load')
        assert nojs.locator('.clrs-implementation .code-box').count() >= 5
        assert 'induction n with' in nojs.locator('.clrs-implementation').text_content()
        assert nojs.evaluate('document.documentElement.scrollWidth <= innerWidth + 1')
        # Old bookmarks should lead directly to both canonical sections without scripts.
        chapter = 'CLRSLean/FourthEdition/Chapter_26/'
        legacy = chapter + 'Section_26_2_4_Algorithms/'
        nojs.goto(base + legacy, wait_until='load')
        check_header(nojs, javascript=False)
        heading = nojs.locator('main h1')
        title = heading.text_content().strip()
        assert 'Internal' not in title and title == nojs.locator('.breadcrumbs .current').text_content().strip()
        fragment = 'Chapter-26-Internal-Parallel-Algorithm-Index'
        assert heading.get_attribute('id') == fragment
        toc = nojs.locator(f'.page-toc a[href="{legacy}#{fragment}"]')
        assert toc.text_content().strip() == title
        for section in ('Section_26_2_Parallel_Matrix_Multiplication', 'Section_26_3_Parallel_Merge_Sort'):
            link = nojs.locator(f'.mod-doc p a[href="{chapter}{section}/"]')
            assert link.is_visible(), section
        assert not errors, errors
        browser.close()
    print('Browser smoke OK: chapter index, responsive header, anchors, search, mobile menu, dark mode, no-JS reading')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base-url', required=True)
    parser.add_argument('--browser')
    parser.add_argument('--screenshots', type=Path, default=Path('/tmp/clrs-reader-smoke'))
    args = parser.parse_args()
    run(args.base_url, args.browser, args.screenshots)
