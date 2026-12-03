"""Replay the complete original degree-28 signed-live arithmetic by the pinned common emitter."""
import argparse,importlib.util
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--emit',type=Path,required=True);p.add_argument('--compare',type=Path);a=p.parse_args()
f=Path(__file__).resolve().parent.parent/'sdirk-eight-depth-seven-d7-signed-live-four-moments-native/generate.py'
s=importlib.util.spec_from_file_location('four_moment_emit',f);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
m.gen(a.repo,a.emit,28,False,a.compare)
