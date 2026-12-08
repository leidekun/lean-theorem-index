#!/usr/bin/env python3
"""Search a Lean declaration index.

Reads every `index_*.jsonl`, `index_*.jsonl.gz` or `index_*.jsonl.xz` in the
index directory (compressed files are decompressed on the fly, so users never
have to unpack anything by hand).

Usage:
    python search_index.py PATTERN [PATTERN ...] [--label L] [--limit N]
                                  [--kind theorem] [--sig] [--files-only]
                                  [--all] [--index-dir DIR]

PATTERN is a case-insensitive regular expression matched against the
declaration name and its statement head.

Each row printed carries `repo` and `path`, so the source can be fetched from
    https://raw.githubusercontent.com/<repo>/<commit>/<path>
(when the row came from an index that has provenance fields).
"""
import argparse
import gzip
import json
import lzma
import re
import sys
from pathlib import Path


def open_maybe(path: Path):
    name = path.name
    if name.endswith(".gz"):
        return gzip.open(path, "rt", encoding="utf-8", errors="replace")
    if name.endswith(".xz"):
        return lzma.open(path, "rt", encoding="utf-8", errors="replace")
    return open(path, encoding="utf-8", errors="replace")


def load(paths, stop_after=0):
    seen = 0
    for path in paths:
        with open_maybe(path) as fh:
            for line in fh:
                try:
                    row = json.loads(line)
                except ValueError:
                    continue
                yield row
                seen += 1
                if stop_after and seen >= stop_after:
                    return


def where(row):
    repo = row.get("repo")
    if repo and row.get("path"):
        return f"{repo}@{row.get('commit','?')}:{row['path']}:{row.get('line','?')}"
    return f"{row.get('file','')}:{row.get('line','')}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("patterns", nargs="+")
    ap.add_argument("--label", default=None)
    ap.add_argument("--limit", type=int, default=40)
    ap.add_argument("--kind", default=None)
    ap.add_argument("--sig", action="store_true")
    ap.add_argument("--files-only", action="store_true")
    ap.add_argument("--fast", type=int, default=0, help="stop after N rows (0 = scan everything)")
    ap.add_argument("--index-dir", default=None)
    args = ap.parse_args()

    here = Path(args.index_dir) if args.index_dir else Path(__file__).resolve().parent
    paths = sorted(
        p
        for p in here.iterdir()
        if p.name.startswith("index_") and (".jsonl" in p.name)
    )
    if not paths:
        sys.exit(f"no index_* files under {here}")

    matchers = [re.compile(p, re.IGNORECASE) for p in args.patterns]
    # Scan everything by default: an early stop silently misses most of a 5.5M-row
    # index and produces false "not found" answers. `--fast` opts back in.
    budget = args.fast if args.fast > 0 else 0

    shown = 0
    total = 0
    files = {}
    for row in load(paths, budget):
        if args.label and row.get("label") != args.label:
            continue
        if args.kind and row.get("kind") != args.kind:
            continue
        hay = row.get("name", "") + " " + row.get("sig", "")
        if not any(m.search(hay) for m in matchers):
            continue
        total += 1
        key = (row.get("label", ""), where(row))
        files[key] = files.get(key, 0) + 1
        if args.files_only:
            continue
        if shown < args.limit:
            shown += 1
            print(f"[{row.get('label','')}] {row.get('kind','')} {row.get('name','')}")
            print(f"    {where(row)}")
            if args.sig:
                print(f"    {row.get('sig','')}")

    print()
    print(f"matched {total} declarations in {len(files)} locations (shown: {shown})")
    for (label, loc), count in sorted(files.items(), key=lambda kv: -kv[1])[:40]:
        print(f"{count:>5}  [{label}]  {loc}")
    if args.fast:
        print("(early stop after %d rows)" % args.fast)


if __name__ == "__main__":
    main()
