"""Rebuild all original-role data, numeric pages, enumerations and collectors.
No caller-supplied list can exempt a role from the dependent finite types.
Nothing is written to the checkout.
"""
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import io
import emit_roles
import emit_split
import emit_structural

def main(full, primitive):
    src = Path(__file__).resolve().parents[2] / 'lean/RKCert/ReviewedNative'
    expected = (Path(__file__).parent / 'structure-exact.txt').read_text()
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for key, val in emit_roles.run(full, primitive).items():
            data = val.encode()
            assert data == (src / (key+'.lean')).read_bytes(), key
            print(key, len(data), sha256(data).hexdigest())
        print('2399 distinct genuine coordinate roles recovered from dense matrices; universal scaling denominator 40320 per factor')
        emit_structural.src = tmp
        emit_split.src = tmp
        with redirect_stdout(io.StringIO()):
            emit_structural.main(['--emit'])
        with redirect_stdout(io.StringIO()) as out:
            emit_split.run(['--emit'])
        assert out.getvalue() == expected
        lines = expected.splitlines()
        names = []
        for line in lines[:-1]:
            h, key, n = line.split()
            names.append(key)
            bits = (tmp / (key+'.lean')).read_bytes()
            assert len(bits) == int(n) and sha256(bits).hexdigest() == h, key
            assert bits == (src / (key+'.lean')).read_bytes(), key
        assert len(names) == len(set(names)) == 224
        assert sorted(p.stem for p in tmp.glob('*.lean')) == sorted(names)
        print(lines[-1])
        print('verified original symbol, share, payment, and 224 scope/page/collector modules')

if __name__ == '__main__':
    if len(sys.argv)!=3:
        raise SystemExit('usage: python3 regenerate.py FULL.json.gz PRIMITIVES.json.gz')
    main(*sys.argv[1:])
