#!/usr/bin/env python3
"""Compute the transitive PaperLib import closure of a Lean file and its size."""
import re
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

ROOT = Path(
    r"D:\HuaweiMoveData\Users\leide\Documents\deepseek-harness\default-workspace\work\goldbach\fp\formal-papers-main"
)
IMPORT = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.MULTILINE)


def path_of(module: str):
    return ROOT / (module.replace(".", "/") + ".lean")


def closure(start: str):
    seen, stack, external = set(), [start], set()
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        p = path_of(mod)
        if not p.is_file():
            external.add(mod)
            continue
        for dep in IMPORT.findall(p.read_text(encoding="utf-8", errors="replace")):
            if dep.startswith("PaperLib."):
                stack.append(dep)
            else:
                external.add(dep)
    return seen, external


def main():
    start = sys.argv[1] if len(sys.argv) > 1 else "PaperLib.Combinatorics.PointPlaneIncidence.RudnevProof"
    mods, external = closure(start)
    total = 0
    print(f"=== PaperLib closure of {start}: {len(mods)} modules ===")
    for m in sorted(mods):
        p = path_of(m)
        n = p.stat().st_size if p.is_file() else 0
        total += n
        print(f"  {n:>9,} B  {m}")
    print(f"\nTOTAL {total:,} B = {total/1024:.1f} KiB = {total/1048576:.2f} MiB")
    print(f"files: {len(mods)} (platform limit 64)  -> {'OK' if len(mods) <= 64 else 'TOO MANY'}")
    print(f"size limit 8 MiB -> {'OK' if total <= 8*1048576 else 'TOO BIG'}")
    nonmathlib = sorted(e for e in external if not e.startswith("Mathlib"))
    print(f"\nnon-Mathlib external imports: {len(nonmathlib)}")
    for e in nonmathlib:
        print("  " + e)


if __name__ == "__main__":
    main()
