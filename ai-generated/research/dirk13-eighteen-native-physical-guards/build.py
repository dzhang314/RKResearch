"""Cold DIRK13 physical-guard replay, or reuse the checked scalar-rule modules."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

p = argparse.ArgumentParser()
p.add_argument('output', type=Path)
p.add_argument('--lean', default='lean')
p.add_argument('--scalar-cache', type=Path,
               help='one checked OLean directory containing the scalar rule and its dependencies')
a = p.parse_args()
out = a.output.resolve()
out.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
if a.scalar_cache:
    cache = a.scalar_cache.resolve()
    assert all((cache / (n + '.olean')).is_file() for n in
               ('D13DensitySites', 'D13DensityFence', 'D13ShortKernelBase'))
    deps = [cache]
else:
    cache = out / 'scalar'
    prev = here.parent / 'dirk13-eighteen-native-scalar-rule' / 'build.py'
    subprocess.run([sys.executable, '-B', str(prev), str(cache), '--lean', a.lean], check=True)
    deps = [cache, cache / 'density', cache / 'density' / 'selected' / 'olean']
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(out), *(str(d) for d in deps), env.get('LEAN_PATH', '')])
names = ('D13PhysicalIntervalsCore', 'D13PhysicalIntervalsAudit', 'D13PhysicalIntervalSound',
         'D13PhysicalGuardActual', 'D13TapSolve')
for n in names:
    subprocess.run([a.lean, '-j1', '-M4400', '-o', str(out / (n + '.olean')), n + '.lean'],
                   cwd=here, env=env, check=True)
