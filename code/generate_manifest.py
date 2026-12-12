#!/usr/bin/env python3
"""Write source revisions, compiler identities, and artifact checksums."""

import datetime
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def sha256(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def main():
    compilers = {}
    for environment in sorted(DATA.glob("environment_*.json")):
        record = json.loads(environment.read_text())
        compiler = record["compiler"]
        key = (compiler["path"], compiler["sha256"], compiler["variant"])
        entry = compilers.setdefault(key, {
            "path": compiler["path"],
            "sha256": compiler["sha256"],
            "version": compiler["version"],
            "variant": compiler["variant"],
            "source_path": compiler["source_path"],
            "source_revision": compiler["source_revision"],
            "environments": [],
        })
        entry["environments"].append(str(environment.relative_to(ROOT)))

    artifacts = []
    for base in (DATA, ROOT / "code", ROOT / "writing", ROOT / "notes"):
        for path in sorted(base.rglob("*")):
            if not path.is_file() or path == DATA / "artifact_manifest.json":
                continue
            if "__pycache__" in path.parts or path.suffix == ".pyc":
                continue
            artifacts.append({
                "path": str(path.relative_to(ROOT)),
                "sha256": sha256(path),
                "bytes": path.stat().st_size,
            })

    manifest = {
        "schema_version": 1,
        "generated_at": datetime.datetime.now().astimezone().isoformat(),
        "compilers": list(compilers.values()),
        "artifacts": artifacts,
    }
    (DATA / "artifact_manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    )


if __name__ == "__main__":
    main()
