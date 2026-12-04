"""Separate data, grid equations, modular arithmetic and final transfer into short serial modules."""
from pathlib import Path
import re,sys,hashlib
d=Path(sys.argv[1]);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def make(nn):
 root='SDIRK8Projective'+nn+'PhysicalFifthTap';f=d/(root+'Resultant.lean');s=f.read_text()
 ns='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.TapFifth'+nn
 pub,body=s.split('namespace '+ns+'\n',1);op,bo=body.split('\n\n',1);body=bo.rsplit('\nend '+ns,1)[0]
 a=body.index('set_option maxRecDepth 16384');b=body.index('def formalNumerator',a)
 c=body.index('set_option maxRecDepth 32768',b);e=body.index('set_option maxRecDepth 24576',c);h=body.index('set_option maxRecDepth 24576',e+12)
 def emit(t,imps,txt):
  target=d/(root+t+'.lean');hdr=pub if not imps else ('module\n\n'+''.join('public import RKCert.ReviewedNative.'+root+i+'\n'for i in imps)+(('import Mathlib.Algebra.Field.ZMod\n') if t=='Resultant' else '')+'\n@[expose] public section\n')
  target.write_text(hdr+'namespace '+ns+'\n'+op+'\n\n'+txt.rstrip()+'\n\nend '+ns+'\n');print(t,nn,sha(target)[:8],target.stat().st_size)
 emit('Data',None,body[:a]+body[b:c])
 emit('Grid',['Data'],body[a:b])
 emit('Arithmetic',['Data'],body[c:h])
 emit('Resultant',['Grid','Arithmetic'],body[h:])
for n in ['One','Two']:make(n)
