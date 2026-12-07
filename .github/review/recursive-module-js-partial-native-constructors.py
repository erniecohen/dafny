#!/usr/bin/env python3
"""Qualify native constructors on partial JavaScript classes with generated methods."""
import runpy
from pathlib import Path

runpy.run_path(str(Path(__file__).with_name("recursive-module-js-require-refinements.py")))["main"](
    required_ancestors=True, partial_native=True)
