"""Exact eighteen-stage real ordinary DIRK13; run against checked restored-block OLeans."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

p = argparse.ArgumentParser()
p.add_argument('output', type=Path)
p.add_argument('--lean', default='lean')
p.add_argument('--restored-cache', type=Path, required=True)
p.add_argument('--compare-generated', action='store_true')
a = p.parse_args()
here = Path(__file__).resolve().parent
out = a.output.resolve()
out.mkdir(parents=True, exist_ok=True)
restored = a.restored_cache.resolve()
assert (restored / 'D13RestoreLiteral.olean').is_file()
generated = ('D13OldBankData', 'D13OldBankActions', 'D13OldBankDecodePower0',
             'D13OldBankDecodePower1', 'D13OldBankDecodePower2', 'D13OldBankDecodeModes',
             'D13OldBankDecode', 'D13OldBankCopy0', 'D13OldBankCopy5', 'D13OldBankCopy7',
             'D13OldBankCopies', 'D13OldBankRaw')
if a.compare_generated:
    with tempfile.TemporaryDirectory(prefix='dirk13-old-bank-') as td:
        tmp = Path(td)
        full = tmp / 'generated-full.lean'
        subprocess.run([sys.executable, '-B', str(here / 'generate_old_bank.py'), str(full)],
                       check=True)
        subprocess.run([sys.executable, '-B', str(here / 'split_old_bank.py'), str(full), str(tmp)],
                       check=True)
        for name in generated:
            f = name + '.lean'
            assert (tmp / f).read_bytes() == (here / f).read_bytes(), f
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(out), str(restored), env.get('LEAN_PATH', '')])
for name in (*generated, 'D13OldBankTrace', 'D13OldBankShift', 'D13LiteralEndpoint'):
    subprocess.run([a.lean, '-j1', '-M4400', '-o', str(out / (name + '.olean')), name + '.lean'],
                   cwd=here, env=env, check=True)
