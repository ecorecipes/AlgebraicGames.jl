#!/usr/bin/env python3
"""Convert Lean 4 source files to Markdown by extracting doc comments.

Usage: python3 lean2md.py file1.lean file2.lean ... > output.md

Doc comments (/-! ... -/ and /-- ... -/) become Markdown text.
Code between doc comments becomes ```lean code blocks.
Import/namespace/universe boilerplate is skipped.
"""
import sys
import re

SKIP_PREFIXES = ('import ', 'namespace ', 'end ', 'open ', 'universe ')

def lean_to_md(text):
    """Convert a single Lean file to Markdown."""
    lines = text.split('\n')
    parts = []
    code_buf = []
    i = 0
    n = len(lines)

    def flush_code():
        nonlocal code_buf
        code = '\n'.join(code_buf).strip()
        if code:
            parts.append(f'\n```lean\n{code}\n```\n')
        code_buf = []

    while i < n:
        line = lines[i]
        stripped = line.strip()

        # Module doc comment: /-! ... -/
        if stripped.startswith('/-!'):
            flush_code()
            # Collect until closing -/
            if '-/' in line.split('/-!', 1)[1]:
                # Single-line
                content = line.split('/-!', 1)[1].rsplit('-/', 1)[0]
                parts.append(content.strip() + '\n')
            else:
                doc = [line.split('/-!', 1)[1]]
                i += 1
                while i < n:
                    if '-/' in lines[i]:
                        doc.append(lines[i].split('-/')[0])
                        break
                    doc.append(lines[i])
                    i += 1
                parts.append('\n'.join(doc).strip() + '\n')
            i += 1
            continue

        # Definition doc comment: /-- ... -/
        if stripped.startswith('/--'):
            flush_code()
            if '-/' in line.split('/--', 1)[1]:
                content = line.split('/--', 1)[1].rsplit('-/', 1)[0]
                parts.append('\n' + content.strip() + '\n')
            else:
                doc = [line.split('/--', 1)[1]]
                i += 1
                while i < n:
                    if '-/' in lines[i]:
                        doc.append(lines[i].split('-/')[0])
                        break
                    doc.append(lines[i])
                    i += 1
                parts.append('\n' + '\n'.join(doc).strip() + '\n')
            i += 1
            continue

        # Skip boilerplate
        if any(stripped.startswith(p) for p in SKIP_PREFIXES):
            i += 1
            continue

        # Code line
        if stripped:
            code_buf.append(line)
        elif code_buf:
            code_buf.append(line)

        i += 1

    flush_code()
    return '\n'.join(parts)


if __name__ == '__main__':
    if len(sys.argv) < 2:
        print("Usage: python3 lean2md.py file1.lean [file2.lean ...]", file=sys.stderr)
        sys.exit(1)

    for path in sys.argv[1:]:
        with open(path) as f:
            text = f.read()
        md = lean_to_md(text)
        print(md)
        print()  # blank line between files
