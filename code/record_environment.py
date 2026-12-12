#!/usr/bin/env python3
"""Record host, compiler-binary, source-revision, and tool provenance."""

import argparse
import datetime
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess


def run(argv):
    try:
        return subprocess.run(
            argv, check=False, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=20,
        ).stdout.strip().splitlines()[0]
    except (OSError, subprocess.TimeoutExpired, IndexError):
        return "unavailable"


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def cpu_info():
    model = platform.processor() or "unknown"
    physical = set()
    logical = 0
    current_physical = None
    current_core = None
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if not line.strip():
                if current_physical is not None and current_core is not None:
                    physical.add((current_physical, current_core))
                current_physical = current_core = None
            elif line.startswith("model name"):
                model = line.split(":", 1)[1].strip()
            elif line.startswith("processor"):
                logical += 1
            elif line.startswith("physical id"):
                current_physical = line.split(":", 1)[1].strip()
            elif line.startswith("core id"):
                current_core = line.split(":", 1)[1].strip()
    except OSError:
        pass
    return {
        "model": model,
        "logical_cpus": logical or (os.cpu_count() or 0),
        "physical_core_ids": len(physical) or None,
    }


def os_pretty_name():
    try:
        for line in Path("/etc/os-release").read_text().splitlines():
            if line.startswith("PRETTY_NAME="):
                return line.split("=", 1)[1].strip().strip('"')
    except OSError:
        pass
    return platform.platform()


def memory_bytes():
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal:"):
                return int(line.split()[1]) * 1024
    except OSError:
        pass
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    parser.add_argument("--experiment", required=True)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--variant", default="clean")
    args = parser.parse_args()

    compiler = str(Path(args.compiler).resolve())
    source = str(Path(args.source).resolve())
    zig14 = os.environ.get(
        "ZIG14", "/home/red-x/zig14/zig-x86_64-linux-0.14.1/zig"
    )
    record = {
        "schema_version": 1,
        "recorded_at": datetime.datetime.now().astimezone().isoformat(),
        "experiment": args.experiment,
        "host": {
            "os": os_pretty_name(),
            "kernel": platform.release(),
            "architecture": platform.machine(),
            "cpu": cpu_info(),
            "memory_total_bytes": memory_bytes(),
        },
        "compiler": {
            "path": compiler,
            "version": run([compiler, "version"]),
            "sha256": sha256(compiler),
            "source_path": source,
            "source_revision": run(["git", "-C", source, "rev-parse", "HEAD"]),
            "source_status": run(["git", "-C", source, "status", "--porcelain"]),
            "variant": args.variant,
        },
        "tools": {
            "python": platform.python_version(),
            "zig_default": run(["zig", "version"]),
            "zig_0_14_1": run([zig14, "version"]),
            "clang": run(["clang", "--version"]),
            "lean": run(["lean", "--version"]),
            "typst": run(["typst", "--version"]),
        },
        "build_protocol": {
            "command": "nizam build INPUT -o OUTPUT --no-cache --lib-dir SOURCE",
            "mode": "compiler default release mode; --debug was not supplied",
            "native_optimization_at_07ef273": "-O2 -fno-strict-aliasing",
            "random_seed": None,
            "workload": "deterministic; no random input generation",
        },
        "environment": {
            key: os.environ.get(key)
            for key in (
                "NIZAM_STD_PATH", "CPATH", "LD_LIBRARY_PATH",
                "ASAN_OPTIONS", "LSAN_OPTIONS",
            )
        },
        "executable_lookup": {
            "clang": shutil.which("clang"),
            "zig": shutil.which("zig"),
        },
    }
    output = Path(args.output)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
