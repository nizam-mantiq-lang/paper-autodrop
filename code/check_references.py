#!/usr/bin/env python3
"""Check bibliography structure, citation coverage, and key metadata."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
REFS = ROOT / "writing/refs.yml"
SECTIONS = ROOT / "writing/sections"
REQUIRED = {
    "jung-rustbelt", "weiss-oxide", "wu-polonius", "cpp-shared-ptr",
    "cpp-unique-ptr", "yang-csmith", "jia-harman-mutation",
    "serebryany-asan", "clang-lsan", "lean4",
}


def main():
    text = REFS.read_text()
    keys = re.findall(r"(?m)^([a-z][a-z0-9-]+):$", text)
    citations = set()
    for path in SECTIONS.glob("*.typ"):
        citations.update(re.findall(r"@([a-z][a-z0-9-]+)", path.read_text()))
    entries = set(keys)
    uncited = sorted(entries - citations)
    duplicates = sorted({key for key in keys if keys.count(key) > 1})
    missing = sorted(REQUIRED - entries)
    doi_records = re.findall(r"(?m)^\s+doi:\s*\"([^\"]+)\"", text)
    duplicate_dois = sorted({doi for doi in doi_records if doi_records.count(doi) > 1})
    checks = {
        "entries": len(keys),
        "unique_entries": len(entries),
        "cited_entries": len(entries & citations),
        "uncited": uncited,
        "duplicate_entries": duplicates,
        "missing_required": missing,
        "doi_records": len(doi_records),
        "duplicate_dois": duplicate_dois,
        "oxide_marked_preprint": "arXiv preprint arXiv:1903.00982v4" in text,
        "polonius_marked_preprint": "arXiv preprint arXiv:2611.06319v1" in text,
    }
    print(checks)
    if uncited or duplicates or missing or duplicate_dois:
        raise SystemExit(1)
    if not checks["oxide_marked_preprint"] or not checks["polonius_marked_preprint"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
