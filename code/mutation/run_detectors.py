#!/usr/bin/env python3
"""Run targeted mutation detectors or the pinned official test-file list."""

import argparse
import csv
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess

ROOT = Path(__file__).resolve().parent.parent.parent
TARGETED = [
    "src/tests/test_borrowck.nz",
    "src/tests/test_nll_borrowck.nz",
    "src/tests/test_cfg_loops_nll.nz",
    "src/tests/test_cfg_branch_disjoint.nz",
]


def sha256(path):
    value = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def official_tests(source):
    text = (source / "src/tests/run_tests.sh").read_text()
    match = re.search(r"TEST_FILES=\(\n(.*?)\n\)", text, re.DOTALL)
    if not match:
        raise RuntimeError("cannot locate TEST_FILES in run_tests.sh")
    return re.findall(r'"([^"]+\.(?:nz|mq))"', match.group(1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--variant", required=True)
    parser.add_argument("--group", choices=["targeted", "self", "suite"], required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()

    compiler = str(Path(args.compiler).resolve())
    source = Path(args.source).resolve()
    group = args.group
    output = Path(args.output).resolve()
    raw = ROOT / "data" / "raw" / "detectors" / group
    raw.mkdir(parents=True, exist_ok=True)
    output.parent.mkdir(parents=True, exist_ok=True)

    env = dict(os.environ)
    env["NIZAM_STD_PATH"] = str(source)
    env["CPATH"] = f"{source}/vendor:{source}:{env.get('CPATH', '')}"
    env["LD_LIBRARY_PATH"] = f"{source}:{env.get('LD_LIBRARY_PATH', '')}"
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    except (ValueError, OSError):
        pass

    rows = []

    def execute(detector, compiler_path, test, tag):
        binary = Path("/tmp/opencode") / f"detector_{group}_{tag}"
        build_log = raw / f"{tag}.build.txt"
        run_log = raw / f"{tag}.run.txt"
        build = subprocess.run(
            [compiler_path, "build", str(source / test), "-o", str(binary),
             "--no-cache", "--lib-dir", str(source)],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            env=env, check=False, timeout=180,
        )
        build_log.write_text(build.stdout)
        run_code = "NOT-RUN"
        if build.returncode == 0:
            run = subprocess.run(
                [str(binary)], text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, env=env, check=False, timeout=180,
            )
            run_log.write_text(run.stdout)
            run_code = run.returncode
        else:
            run_log.write_text("not run because compilation failed\n")
        detected = build.returncode != 0 or run_code != 0
        rows.append({
            "detector": detector,
            "build_exit": build.returncode,
            "run_exit": run_code,
            "mutant_detected": str(detected).lower(),
            "ver": subprocess.run(
                [compiler_path, "version"], text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, check=False,
            ).stdout.strip().splitlines()[0],
            "commit": subprocess.run(
                ["git", "-C", str(source), "rev-parse", "--short=7", "HEAD"],
                text=True, stdout=subprocess.PIPE, check=True,
            ).stdout.strip(),
            "variant": args.variant,
            "compiler_sha256": sha256(compiler_path),
            "raw_build": str(build_log.relative_to(ROOT)),
            "raw_run": str(run_log.relative_to(ROOT)),
        })

    if group == "targeted":
        for test in TARGETED:
            execute(test, compiler, test, Path(test).stem)
    elif group == "suite":
        tests = official_tests(source)
        for test in tests:
            execute(test, compiler, test, Path(test).stem)
    else:
        self_binary = "/tmp/opencode/detector_self_compiler"
        build_log = raw / "self_compiler.build.txt"
        build = subprocess.run(
            [compiler, "build", str(source / "src/main.nz"), "-o", self_binary,
             "--no-cache", "--lib-dir", str(source)],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            env=env, check=False, timeout=600,
        )
        build_log.write_text(build.stdout)
        rows.append({
            "detector": "self-compilation",
            "build_exit": build.returncode,
            "run_exit": "NOT-APPLICABLE",
            "mutant_detected": str(build.returncode != 0).lower(),
            "ver": subprocess.run(
                [compiler, "version"], text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, check=False,
            ).stdout.strip().splitlines()[0],
            "commit": subprocess.run(
                ["git", "-C", str(source), "rev-parse", "--short=7", "HEAD"],
                text=True, stdout=subprocess.PIPE, check=True,
            ).stdout.strip(),
            "variant": args.variant,
            "compiler_sha256": sha256(compiler),
            "raw_build": str(build_log.relative_to(ROOT)),
            "raw_run": "",
        })
        if build.returncode == 0:
            execute(
                "self-built compiler on src/tests/test_borrowck.nz",
                self_binary, "src/tests/test_borrowck.nz", "self_test_borrowck",
            )

    fields = [
        "detector", "build_exit", "run_exit", "mutant_detected", "ver",
        "commit", "variant", "compiler_sha256", "raw_build", "raw_run",
    ]
    with output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "group": group,
        "recorded_at": datetime.datetime.now().astimezone().isoformat(),
        "compiler": compiler,
        "source": str(source),
        "variant": args.variant,
        "total": len(rows),
        "detected": sum(row["mutant_detected"] == "true" for row in rows),
        "passed": sum(row["mutant_detected"] == "false" for row in rows),
        "csv": str(output.relative_to(ROOT)),
    }
    output.with_suffix(".json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
