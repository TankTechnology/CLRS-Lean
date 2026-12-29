"""Lean source paths and lexical helpers shared by the repository checks."""

from pathlib import Path


def module_source(root: Path, module: str) -> Path:
    """Resolve a Lean library module under the project's src directory."""
    return (root / "src").joinpath(*module.split(".")).with_suffix(".lean")


def strip_lean_comments_and_strings(text: str) -> str:
    """Blank Lean comments and strings while preserving token offsets and source lines."""
    output: list[str] = []
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < len(text):
        pair = text[i : i + 2]

        if in_line_comment:
            if text[i] == "\n":
                in_line_comment = False
                output.append("\n")
            else:
                output.append(" ")
            i += 1
            continue

        if block_depth:
            if pair == "/-":
                block_depth += 1
                output.extend("  ")
                i += 2
            elif pair == "-/":
                block_depth -= 1
                output.extend("  ")
                i += 2
            else:
                output.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue

        if in_string:
            if text[i] == "\\" and i + 1 < len(text):
                output.extend(" \n" if text[i + 1] == "\n" else "  ")
                i += 2
            elif text[i] == '"':
                in_string = False
                output.append(" ")
                i += 1
            else:
                output.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue

        if pair == "--":
            in_line_comment = True
            output.extend("  ")
            i += 2
        elif pair == "/-":
            block_depth = 1
            output.extend("  ")
            i += 2
        elif text[i] == '"':
            in_string = True
            output.append(" ")
            i += 1
        else:
            output.append(text[i])
            i += 1

    if block_depth:
        raise SystemExit("Unclosed Lean block comment")
    return "".join(output)
