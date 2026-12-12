"""Extract C# string literals (regular, verbatim, raw; interpolated ones skipped) from every .cs file under the given
directories. Writes one line per distinct literal: "<relpath>:<line>\t<json string>".

    python -I extract_literals.py <repository-root> <out.tsv> dotnet/tests

The test-literal corpus of the without-detachment replay (the same extractor measured the never-passing-read corpus of
Option B, December 2026). Every literal is a candidate program: the probe evaluates only those the front end accepts.
"""
import json, os, sys, re

ESC = {'n': '\n', 't': '\t', 'r': '\r', '0': '\0', '\\': '\\', '"': '"', "'": "'", 'a': '\a', 'b': '\b', 'f': '\f', 'v': '\v'}

def raw_content(text, i, quotes):
    # text[i:i+quotes] is the opening; find the closing run of the same length
    j = i + quotes
    close = '"' * quotes
    end = text.find(close, j)
    if end < 0:
        return None, len(text)
    body = text[j:end]
    k = end + quotes
    # multi-line raw: strip first/last line, remove the closing line's indentation
    if '\n' in body:
        lines = body.split('\n')
        first, last = lines[0], lines[-1]
        if first.strip() == '' and last.strip() == '':
            indent = last
            inner = lines[1:-1]
            out = []
            for line in inner:
                if line.startswith(indent):
                    out.append(line[len(indent):])
                else:
                    out.append(line.lstrip())
            return '\n'.join(l.rstrip('\r') for l in out), k
    return body, k

def scan(text):
    i, n = 0, len(text)
    line = 1
    while i < n:
        c = text[i]
        if c == '\n':
            line += 1; i += 1; continue
        if text.startswith('//', i):
            e = text.find('\n', i); i = n if e < 0 else e; continue
        if text.startswith('/*', i):
            e = text.find('*/', i + 2); seg = text[i:(n if e < 0 else e + 2)]; line += seg.count('\n'); i = n if e < 0 else e + 2; continue
        if c == "'":
            # char literal
            m = re.match(r"'(\\.|\\u[0-9a-fA-F]{4}|[^'\\])'", text[i:i+8])
            i += len(m.group(0)) if m else 1; continue
        interp = False
        start = i
        if c == '$' or (c == '@' and i + 1 < n and text[i+1] in '$"'):
            # prefixes
            j = i
            while j < n and text[j] in '$@': j += 1
            if j < n and text[j] == '"':
                prefix = text[i:j]
                interp = '$' in prefix
                verbatim = '@' in prefix
                i = j
                c = '"'
            else:
                i += 1; continue
        else:
            verbatim = False
        if c != '"':
            i += 1; continue
        startline = line
        q = 0
        while i + q < n and text[i + q] == '"': q += 1
        if q >= 3:
            body, k = raw_content(text, i, q)
            line += text[i:k].count('\n'); i = k
            if body is not None and not interp:
                yield startline, body
            continue
        if q == 2 and not verbatim:
            i += 2
            if not interp: yield startline, ''
            continue
        # regular or verbatim
        i += 1
        out = []
        while i < n:
            ch = text[i]
            if verbatim:
                if ch == '"':
                    if i + 1 < n and text[i+1] == '"': out.append('"'); i += 2; continue
                    i += 1; break
                if ch == '\n': line += 1
                out.append(ch); i += 1; continue
            if ch == '\\' and i + 1 < n:
                nx = text[i+1]
                if nx == 'u' and i + 5 < n:
                    try: out.append(chr(int(text[i+2:i+6], 16))); i += 6; continue
                    except ValueError: pass
                out.append(ESC.get(nx, nx)); i += 2; continue
            if ch == '"': i += 1; break
            if ch == '\n': line += 1; break
            out.append(ch); i += 1
        if not interp:
            yield startline, ''.join(out)

def main():
    root, out_path = sys.argv[1], sys.argv[2]
    dirs = sys.argv[3:]
    seen = set()
    count = 0
    with open(out_path, 'w', encoding='utf-8', newline='\n') as out:
        for d in dirs:
            for dp, dn, fn in os.walk(os.path.join(root, d)):
                if os.sep + 'bin' in dp or os.sep + 'obj' in dp: continue
                for f in sorted(fn):
                    if not f.endswith('.cs'): continue
                    p = os.path.join(dp, f)
                    text = open(p, encoding='utf-8-sig', errors='replace').read()
                    rel = os.path.relpath(p, root).replace('\\', '/')
                    for ln, lit in scan(text):
                        if len(lit) < 3 or not re.search(r'[A-Za-z0-9]', lit) or lit in seen: continue
                        seen.add(lit)
                        out.write(f"{rel}:{ln}\t{json.dumps(lit, ensure_ascii=True)}\n")
                        count += 1
    print(count)

main()
