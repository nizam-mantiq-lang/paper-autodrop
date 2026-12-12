#!/usr/bin/env python3
"""Measure interleaved portstress trials and summarize raw wall-clock data."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import statistics
import subprocess
import time


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


def digest_file(path):
    value = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def text_bytes(binary):
    result = subprocess.run(
        ["size", "-A", binary], check=True, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    for line in result.stdout.splitlines():
        fields = line.split()
        if fields and fields[0] == ".text":
            return int(fields[1])
    raise RuntimeError(f"no .text section reported for {binary}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=21)
    parser.add_argument("--warmups", type=int, default=3)
    parser.add_argument("--raw", required=True)
    parser.add_argument("--summary", required=True)
    parser.add_argument("--ver", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--compiler-sha", required=True)
    parser.add_argument("binaries", nargs="+", help="CONFIG=PATH")
    args = parser.parse_args()
    if args.runs < 2 or args.warmups < 0:
        parser.error("at least two measured runs and nonnegative warmups required")

    configs = []
    for spec in args.binaries:
        name, path = spec.split("=", 1)
        configs.append((name, str(Path(path).resolve())))

    raw_path = Path(args.raw)
    raw_path.parent.mkdir(parents=True, exist_ok=True)
    fields = [
        "sequence", "phase", "config", "iteration", "time_ns", "exit",
        "stdout_sha256", "binary_bytes", "text_bytes", "ver", "commit",
        "compiler_sha256", "binary_sha256",
    ]
    samples = {name: [] for name, _ in configs}
    outputs = {}
    sequence = 0

    with raw_path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()

        def execute(phase, name, binary, iteration):
            nonlocal sequence
            env = dict(os.environ)
            started = time.perf_counter_ns()
            result = subprocess.run(
                [binary], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                env=env, check=False, timeout=60,
            )
            elapsed = time.perf_counter_ns() - started
            row = {
                "sequence": sequence,
                "phase": phase,
                "config": name,
                "iteration": iteration,
                "time_ns": elapsed,
                "exit": result.returncode,
                "stdout_sha256": digest_bytes(result.stdout),
                "binary_bytes": Path(binary).stat().st_size,
                "text_bytes": text_bytes(binary),
                "ver": args.ver,
                "commit": args.commit,
                "compiler_sha256": args.compiler_sha,
                "binary_sha256": digest_file(binary),
            }
            writer.writerow(row)
            stream.flush()
            sequence += 1
            if result.returncode != 0:
                raise RuntimeError(
                    f"{name} exited {result.returncode}: {result.stdout.decode(errors='replace')}"
                )
            if phase == "measured":
                samples[name].append(elapsed)
                outputs.setdefault(name, result.stdout)
                if outputs[name] != result.stdout:
                    raise RuntimeError(f"nondeterministic output for {name}")

        for iteration in range(args.warmups):
            for name, binary in configs:
                execute("warmup", name, binary, iteration)

        # Rotate the order at each sequence index to reduce systematic drift.
        for iteration in range(args.runs):
            for offset in range(len(configs)):
                index = (iteration + offset) % len(configs)
                name, binary = configs[index]
                execute("measured", name, binary, iteration)

    if len(set(outputs.values())) != 1:
        raise RuntimeError("configurations produced different output")
    expected = b"total=11468800\n"
    actual = next(iter(outputs.values()))
    if actual != expected:
        raise RuntimeError(f"unexpected workload output: {actual!r}")

    summary_path = Path(args.summary)
    summary_fields = [
        "config", "binary_bytes", "text_bytes", "time_median_ns",
        "time_mean_ns", "time_stdev_ns", "time_min_ns", "time_max_ns",
        "runs", "warmups", "ver", "commit", "compiler_sha256",
        "binary_sha256", "stdout_sha256",
    ]
    with summary_path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=summary_fields, lineterminator="\n")
        writer.writeheader()
        for name, binary in configs:
            values = samples[name]
            writer.writerow({
                "config": name,
                "binary_bytes": Path(binary).stat().st_size,
                "text_bytes": text_bytes(binary),
                "time_median_ns": int(statistics.median(values)),
                "time_mean_ns": round(statistics.mean(values), 3),
                "time_stdev_ns": round(statistics.stdev(values), 3),
                "time_min_ns": min(values),
                "time_max_ns": max(values),
                "runs": len(values),
                "warmups": args.warmups,
                "ver": args.ver,
                "commit": args.commit,
                "compiler_sha256": args.compiler_sha,
                "binary_sha256": digest_file(binary),
                "stdout_sha256": digest_bytes(actual),
            })


if __name__ == "__main__":
    main()
