#!/usr/bin/env python3
"""
Top-level zero-dependency verification runner for `neos-3603137-hoteo` and `neos-3355323-arnon`.
Safe under `python3 -B -OO` (contains zero `assert` statements).
"""
from __future__ import annotations

import ast
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def run_suite(subdir: str, script: str, extra_args: list[str]) -> None:
    cmd = [sys.executable, "-B", "-OO", script, *extra_args]
    print(f"\n>>> Running {subdir}/{script} {' '.join(extra_args)}".rstrip())
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(ROOT / subdir), check=False)
    require(proc.returncode == 0, f"{subdir}/{script} failed with exit code {proc.returncode}")
    print(f">>> {subdir}/{script} PASSED in {time.perf_counter() - t0:.2f}s")


def audit_archive_hygiene() -> None:
    win_re = re.compile(r"[A-Za-z]:[\\/]Users[\\/]", re.IGNORECASE)
    wsl_re = re.compile(r"/mnt/[a-z]/", re.IGNORECASE)
    py_count = 0
    txt_count = 0
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or p.suffix.lower() in {".gz", ".exe", ".out"}:
            continue
        require("__pycache__" not in p.parts, f"Unexpected __pycache__ file: {p.relative_to(ROOT)}")
        rel = p.relative_to(ROOT).as_posix()
        txt = p.read_text(encoding="utf-8")
        txt_count += 1
        require(win_re.search(txt) is None, f"Windows path leak in {rel}")
        require(wsl_re.search(txt) is None, f"WSL mount path leak in {rel}")
        if p.suffix == ".py":
            tree = ast.parse(txt, filename=rel)
            for node in ast.walk(tree):
                require(not isinstance(node, ast.Assert), f"Forbidden assert statement in {rel}")
            py_count += 1
    print(f"\n>>> Archive hygiene verified: {txt_count} text files ({py_count} Python scripts), 0 asserts, 0 path leaks.")


def main() -> None:
    t0 = time.perf_counter()
    extra = ["--full-cpp"] if "--full-cpp" in sys.argv[1:] else []
    print("==========================================================================")
    print("  MIPLIB 2017 Infeasibility Verification: neos-3603137-hoteo & arnon")
    print("==========================================================================")
    run_suite("hoteo", "verify_hoteo_portfolio_exact.py", extra)
    run_suite("arnon", "verify_arnon_portfolio_exact.py", extra)
    audit_archive_hygiene()
    print("==========================================================================")
    print(f"  Total elapsed time: {time.perf_counter() - t0:.2f}s")
    print("==========================================================================")
    print("BOTH INSTANCES VERIFIED END-TO-END (EXIT 0)")


if __name__ == "__main__":
    main()
