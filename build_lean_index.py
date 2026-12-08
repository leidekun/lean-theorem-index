#!/usr/bin/env python3
"""Build a searchable index of theorem/lemma statements from Lean sources.

Usage:
    python build_lean_index.py --root PATH --out OUT.jsonl [--jobs N] [--label NAME]

Each output line is a JSON object:
    {"label": str, "file": str, "line": int, "kind": str, "name": str, "sig": str}

`kind` is one of theorem/lemma/def/abbrev/structure/class/instance/example.
`sig` is the declaration head: the name plus the type up to the first `:=` or
`where` that sits at bracket depth 0, whitespace-collapsed and truncated.
"""
import argparse
import json
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+|scoped\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|example)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.\u00c0-\uffff]*)",
    re.MULTILINE,
)

MAX_SIG = 400


def head_of(text: str, start: int) -> str:
    """Return the declaration head starting at `start`, stopping at depth-0 `:=` / `where`."""
    depth = 0
    i = start
    n = len(text)
    limit = start + 4000
    while i < n and i < limit:
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ":" and text.startswith(":=", i):
                break
            if text.startswith("where", i) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
                break
        i += 1
    return text[start:i]


def scan_file(path: str):
    try:
        text = Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return []
    if "sorry" in text and "theorem" not in text:
        return []
    rows = []
    for m in DECL.finditer(text):
        kind, name = m.group(1), m.group(2)
        if kind == "instance" and name in {"inst", "of"}:
            continue
        line = text.count("\n", 0, m.start()) + 1
        sig = head_of(text, m.start(1))
        sig = re.sub(r"\s+", " ", sig).strip()
        if len(sig) > MAX_SIG:
            sig = sig[:MAX_SIG]
        rows.append({"file": path, "line": line, "kind": kind, "name": name, "sig": sig})
    return rows


def iter_lean(root: Path):
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in {".git", ".lake", "build", "node_modules"}]
        for fn in filenames:
            if fn.endswith(".lean"):
                yield str(Path(dirpath) / fn)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=0)
    ap.add_argument("--label", default="")
    args = ap.parse_args()

    root = Path(args.root)
    files = sorted(iter_lean(root))
    jobs = args.jobs or min(16, os.cpu_count() or 4)
    print(f"[{args.label}] {len(files)} lean files under {root}, jobs={jobs}", flush=True)

    total = 0
    with open(args.out, "w", encoding="utf-8") as out:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            for k, rows in enumerate(pool.map(scan_file, files, chunksize=16), 1):
                for r in rows:
                    r["label"] = args.label
                    out.write(json.dumps(r, ensure_ascii=False) + "\n")
                    total += 1
                if k % 2000 == 0:
                    print(f"  {k}/{len(files)} files, {total} decls", flush=True)
    print(f"[{args.label}] done: {total} declarations -> {args.out}", flush=True)


if __name__ == "__main__":
    main()
