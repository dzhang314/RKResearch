"""Byte-regenerate the four arithmetic modules; leave the checkout unchanged."""
from pathlib import Path
import sys,subprocess,tempfile
d=Path(__file__).resolve().parent
r=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else d.parent
l=d.parents[1]/'lean/RKCert/ReviewedNative'
with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp)
    subprocess.run([sys.executable,'-B',str(d/'ratio.py'),str(t),str(r)],check=True)
    fs=sorted(t.glob('*.lean'));assert len(fs)==4
    for f in fs:assert f.read_bytes()==(l/f.name).read_bytes(),f.name
    print('All four generated Lean sources reproduce byte for byte.')
