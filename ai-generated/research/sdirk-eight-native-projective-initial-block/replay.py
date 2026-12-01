"""Cold rebuild the general residue lemma and an independent public consumer.
Usage: python3 replay.py /absolute/bin/lean (with pinned Mathlib in LEAN_PATH).
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,shutil,subprocess,sys
d=Path(__file__).resolve().parent;src=Path('RKCert/ReviewedNative/ResidueLowestBlock.lean')
with TemporaryDirectory(prefix='rk-lowest-block-')as tmp:
 w=Path(tmp);(w/src.parent).mkdir(parents=True);shutil.copyfile(d.parents[1]/'lean'/src,w/src);shutil.copyfile(d/'PublicConsumer.lean',w/'PublicConsumer.lean')
 env={**os.environ,'LEAN_PATH':os.pathsep.join(filter(None,[str(w),os.environ.get('LEAN_PATH')]))}
 for args in (['-o',str(src.with_suffix('.olean')),str(src)],['PublicConsumer.lean']):
  subprocess.run([sys.argv[1],'-j1','--root=.',*args],cwd=w,env=env,check=True,timeout=30)
