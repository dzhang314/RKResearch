"""Ordered guarded physical DIRK13 rebuild from the checked scalar-rule modules."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

p = argparse.ArgumentParser()
p.add_argument('output', type=Path)
p.add_argument('--lean', default='lean')
p.add_argument('--scalar-cache', type=Path, required=True)
p.add_argument('--compare-generated', action='store_true')
a = p.parse_args()
here = Path(__file__).resolve().parent
out = a.output.resolve()
scalar = a.scalar_cache.resolve()
assert (scalar / 'D13DensitySites.olean').is_file()
guard, tail, bridge, endpoint = (out / k for k in ('guard', 'tail', 'bridge', 'endpoint'))
bridge.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(str(x) for x in
                                  (bridge, tail, guard, scalar, env.get('LEAN_PATH', '')))

def python(folder, script, *args):
    wd = here.parent / folder
    subprocess.run([sys.executable, '-B', script, *(str(x) for x in args)],
                   cwd=wd, env=env, check=True)

def lean(folder, *modules):
    wd = here.parent / folder
    for n in modules:
        subprocess.run([a.lean, '-j1', '-M4400', '-o', str(bridge / (n + '.olean')),
                        n + '.lean'], cwd=wd, env=env, check=True)

compare = ['--compare-generated'] if a.compare_generated else []
python('dirk13-eighteen-native-physical-guards', 'build.py', guard, '--lean', a.lean,
       '--scalar-cache', scalar)
python('dirk13-eighteen-native-tail-reads', 'build.py', tail, '--lean', a.lean,
       '--guard-cache', guard, *compare)
lean('dirk13-eighteen-native-reverse-reads', 'D13ReverseLiteral')
if a.compare_generated:
    file = out / 'D13WeightedPoly.reproduced.lean'
    folder = 'dirk13-eighteen-native-signed-transpose'
    python(folder, 'generate_weighted_poly.py', file)
    assert file.read_bytes() == (here.parent / folder / 'D13WeightedPoly.lean').read_bytes()
lean('dirk13-eighteen-native-signed-transpose', 'D13WeightedFold', 'D13WeightedPoly',
     'D13WeightedReads')
lean('dirk13-eighteen-native-restored-new-block', 'D13BarycentricPay', 'D13Outputs',
     'D13RestoreLiteral')
python(here.name, 'build.py', endpoint, '--lean', a.lean, '--restored-cache', bridge, *compare)
