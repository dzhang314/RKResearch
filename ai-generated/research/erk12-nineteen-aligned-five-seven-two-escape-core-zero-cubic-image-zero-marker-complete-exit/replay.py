#!/usr/bin/env python3
from pathlib import Path
from runpy import run_path

for script in ('unpaired.py', 'paired.py'):
    run_path(str(Path(__file__).with_name(script)), run_name='__main__')
