"""Rebuild all generated native original-field files, optionally comparing every source byte."""
from pathlib import Path
import argparse,hashlib
import blind_model_polynomials,blind_original_reads,blind_sextic_native,blind_donor_file
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--emit',type=Path,required=True);ap.add_argument('--compare',type=Path);ap.add_argument('--degree',type=int,choices=(7,28),required=True);a=ap.parse_args()
 a.emit.mkdir(parents=True,exist_ok=True);assert not any(a.emit.iterdir()),'expected an empty output directory'
 if a.degree==7:blind_model_polynomials.make(a.emit)
 blind_sextic_native.generate(a.repo,a.repo/'ai-generated/lean/RKCert/ReviewedNative',a.degree,a.emit)
 blind_original_reads.gen(a.repo,a.degree,a.emit);blind_donor_file.generate(a.repo,a.degree,a.emit)
 h=hashlib.sha256();leaves=sorted(a.emit.glob('*.lean'))
 for f in leaves:
  data=f.read_bytes();h.update((hashlib.sha256(data).hexdigest()+'  '+f.name+'\n').encode())
  if a.compare:assert data==(a.compare/f.name).read_bytes(),f.name
 print('original d',a.degree,':',len(leaves),'generated modules,',sum(f.stat().st_size for f in leaves),'bytes, source bank SHA256',h.hexdigest())
if __name__=='__main__':main()
