"""Native fifth/sixth real DIRK13 tail, reusing exact guard and RKCert imports."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

p = argparse.ArgumentParser()
p.add_argument('output', type=Path)
p.add_argument('--lean', default='lean')
p.add_argument('--guard-cache', type=Path, required=True)
p.add_argument('--compare-generated', action='store_true')
a = p.parse_args()
here = Path(__file__).resolve().parent
out = a.output.resolve()
out.mkdir(parents=True, exist_ok=True)
guard = a.guard_cache.resolve()
assert (guard / 'D13TapSolve.olean').is_file()
if a.compare_generated:
    for src, gen in [('D13FifthAlgebra', 'fifth_algebra'), ('D13TailBinding', 'tail_binding'),
                     ('D13TailPolynomial', 'tail_poly')]:
        t = out / (src + '.lean')
        subprocess.run([sys.executable, '-B', str(here / ('generate_' + gen + '.py')), str(t)],
                       check=True)
        assert t.read_bytes() == (here / (src + '.lean')).read_bytes(), src
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(out), str(guard), env.get('LEAN_PATH', '')])
for n in ('D13FifthAlgebra', 'D13TailBinding', 'D13TailPolynomial', 'D13TailReads'):
    subprocess.run([a.lean, '-j1', '-M4400', '-o', str(out / (n + '.olean')), n + '.lean'],
                   cwd=here, env=env, check=True)
