"""Recheck the original signed nodal equations, independently of the Lean emitter."""
from pathlib import Path
import hashlib,subprocess,sys
r=Path(__file__).resolve().parent
other=r.parent/'sdirk-eight-nine-chain-signed-undetected-seven-nodal'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(other/'SHA256SUMS')=='9f7cdc31166e4aa9eb57dda93392c7fc0fa14411621c943bf96501accf7027db'
assert sha(other/'direct.py')==next(line.split()[0] for line in (other/'SHA256SUMS').read_text().splitlines() if line.endswith('  direct.py'))
out=subprocess.check_output([sys.executable,'-B',str(other/'direct.py')])
assert hashlib.sha256(out).hexdigest()=='90d32be64c0b51ec0d9dc5419dab78393524019accf9243452041ecc4d6c2fa1'
sys.stdout.buffer.write(out)
