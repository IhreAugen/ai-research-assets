"""Check the English manuscript's result labels and the Chinese index against Lean.

Run after lake build. The index is read-only. This checks correspondence of names
and source ranges. It cannot check the interpretation of a mathematical sentence.
"""
from pathlib import Path
import re
import subprocess
import sys


def require(test, message):
    if not test:
        raise SystemExit(message)


def main():
    root = Path(__file__).resolve().parent
    tex = (root.parent / "bkp-expanded.tex").read_text(encoding="utf-8-sig").splitlines()
    index = (root / "全稿核验.md").read_text(encoding="utf-8-sig").splitlines()
    result = subprocess.run(["lake", "env", "lean", "Paper.lean"], cwd=root,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace")
    if result.returncode or re.search(r"(?m)^.*(?:error:|warning:|sorryAx)", result.stdout):
        sys.stderr.write(result.stdout[-2500:])
        raise SystemExit("Paper.lean failed")
    records = re.findall(r"^\[([a-z:]+)\] BKP\.(\w+):(\d+) / BKP\.(\S+)$",
                         result.stdout, re.M)
    summary = re.search(r"(\d+) groups, (\d+) entries, (\d+) distinct theorems,", result.stdout)
    require(summary and records, "Missing checker output")
    groups, entries, names = map(int, summary.groups())
    require(entries == len(records) == names, "Missing or repeated declaration")
    table = {}
    for tag, src, line, decl in records:
        target = f"BKP/{src}.lean"
        source = (root / target).read_text(encoding="utf-8-sig").splitlines()
        short = decl.split(".")[-1]
        require(0 < int(line) <= len(source) and short in source[int(line) - 1],
                f"Rebuild and check {target} line {line} for {decl}")
        table.setdefault(tag, []).append((short, target, line))
    require(len(table) == groups, "Unexpected group count")
    start = re.compile(r"\\begin\{(theorem|corollary|lemma|proposition)\}")
    label = re.compile(r"\\label\{([^}]+)\}")
    headings = {"theorem": "定理", "corollary": "推论", "lemma": "引理", "proposition": "命题"}
    numbered = {}
    for i, s in enumerate(tex, 1):
        if s.lstrip().startswith("%"):
            continue
        if m := start.search(s):
            labels = label.findall(s)
            require(len(labels) == 1, f"Expected a label at TeX line {i}")
            tag = labels[0]
            require(tag in table and tag not in numbered, f"Check {tag} at TeX line {i}")
            numbered[tag] = f"{headings[m[1]]} {len(numbered)+1}"
    require(numbered, "No numbered results in manuscript")
    seen = set()
    for s in index:
        if not s.startswith("| [") or "](../bkp-expanded.tex#L" not in s:
            continue
        m = re.search(r"\[`([a-z:]+)`\]\(\.\./bkp-expanded\.tex#L(\d+)\)", s)
        require(m, f"Malformed manuscript link {s[:100]}")
        tag, line = m[1], int(m[2])
        require(tag in table and tag not in seen, f"Missing or repeated tag {tag}")
        seen.add(tag)
        matches = [i for i, row in enumerate(tex, 1) if tag in label.findall(row)]
        require(matches == [line], f"Incorrect or duplicate TeX source location for {tag}")
        if tag in numbered:
            require(s.startswith(f"| [{numbered[tag]}]("), f"Result number mismatch for {tag}")
        links = re.findall(r"\[`([^`]+)`\]\((BKP/\w+\.lean)#L(\d+)\)", s)
        require(links == table[tag], f"Lean names or positions differ in {tag}")
    require(seen == set(table), f"Missing entries {sorted(set(table) - seen)}")
    print(f"OK: {len(numbered)} numbered results, {len(seen)} groups, {names} theorem locations")


if __name__ == "__main__":
    main()
