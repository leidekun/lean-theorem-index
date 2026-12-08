#!/usr/bin/env python3
"""Rewrite an index JSONL so every row carries repo provenance.

A row becomes:
    {"repo": "owner/name", "commit": "...", "path": "...", "line": N,
     "kind": "...", "name": "...", "sig": "...", "label": "..."}

`path` is the file path relative to the repository root, so a consumer can
fetch the source with
    https://raw.githubusercontent.com/<repo>/<commit>/<path>
"""
import argparse
import json
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

# (local prefix, repo, commit, repo-relative prefix)
MAPPINGS = [
    (
        r"repo\lean\Conjectures",
        "CGandGameEngineLearner/goldbach-proofs",
        "fb471cd6",
        "lean/Conjectures",
    ),
    (
        r"repo\lean\Migrated",
        "CGandGameEngineLearner/goldbach-proofs",
        "fb471cd6",
        "lean/Migrated",
    ),
    (
        r"repo\lean\.lake\packages\mathlib\Mathlib",
        "leanprover-community/mathlib4",
        "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
        "Mathlib",
    ),
    (
        r"fp_full\formal-papers-main\PaperLib",
        "google-deepmind/formal-papers",
        "main",
        "PaperLib",
    ),
    (
        r"fp\formal-papers-main\PaperLib",
        "google-deepmind/formal-papers",
        "main",
        "PaperLib",
    ),
]


def map_path(local):
    norm = local.replace("/", "\\")
    for prefix, repo, commit, rel in MAPPINGS:
        if norm.startswith(prefix + "\\"):
            tail = norm[len(prefix) + 1:].replace("\\", "/")
            return repo, commit, rel + "/" + tail
    return None, None, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("dst")
    args = ap.parse_args()

    total = 0
    unmapped = 0
    with open(args.src, encoding="utf-8") as fin, open(args.dst, "w", encoding="utf-8") as fout:
        for line in fin:
            try:
                row = json.loads(line)
            except ValueError:
                continue
            repo, commit, path = map_path(row.pop("file", ""))
            if repo is None:
                unmapped += 1
                continue
            row["repo"] = repo
            row["commit"] = commit
            row["path"] = path
            fout.write(json.dumps(row, ensure_ascii=False) + "\n")
            total += 1
    print(f"{args.dst}: {total:,} rows written, {unmapped:,} unmapped")


if __name__ == "__main__":
    main()
