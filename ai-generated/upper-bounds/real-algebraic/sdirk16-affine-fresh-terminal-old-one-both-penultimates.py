#!/usr/bin/env python3
"""Compatibility entry point for the exact old-second-1 replay."""
from pathlib import Path
from runpy import run_path

shared=Path(__file__).resolve().with_name("sdirk16-affine-fresh-terminal-side-second-all.py")
run_path(str(shared))["run"]((0,))
