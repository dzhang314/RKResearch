"""The certificate uses the original unnormalized equations, not fitting residuals."""
from pathlib import Path
import sys,hashlib
prev=Path(__file__).resolve().parents[1]/'dirk14-five-rough-real-order-thirteen-first-mixed-cut'
dg=hashlib.sha256;m=(prev/'SHA256SUMS').read_bytes()
assert dg(m).hexdigest()=='72d5bf55eb7d8c710071c5003763dd03b4eeaa41ac4219ba7b744668de08276d'
for line in m.decode().splitlines():
    val,f=line.split();assert dg((prev/f).read_bytes()).hexdigest()==val
sys.path.insert(0,str(prev))
from at10method import *
import dynamiccutjets as dc
FB=[('.12','.125'),('.4483','.4485'),('.604','.607')]
MB=[('.297','.301'),('.798','.802'),('.934','.94')]
QB=[('.414','.418'),('.631','.638'),('.830','.835')]
def gate(*q,ret=False):
    v=list(q)
    H=dc.eval11(*v,ret=True);c11a,c11b,c10b=H['cuts'][:3]
    res=H['cons']+[c11a,c11b,c10b,H['E'](H['p12'],H['h3'],H['S13'])]
    return (H,v,res)if ret else res
def certify():
    oldm=dc.calc8.__globals__['rootsin'];oldr=dc.rootsin;oldp=dc.chosen
    dc.calc8.__globals__['rootsin']=lambda p,b:oldm(p,MB);dc.rootsin=lambda p,b:oldm(p,FB);dc.chosen=(0,2,1)
    try:
        seed='.05963480965 .18070907408 .44867211666 .60904783513 .49885671502 .41318506885 .39086454353 1.47571650645 -.12351331605 .94347864872 .85112831397'.split()
        bx,de,rr,off=contraction(gate,seed,11,radius='1e-147')
        nz(de);h,v,res=gate(*bx,ret=True);check(res,'1e-96')
        print('eleven unnormalized equations, true Jacobian, strict contraction',de.str(14),rr.str(9))
        print('four virtual sites and first measured clock',*[v.str(13)for v in v[:5]])
        print('true first five rough sites',*[t.str(12)for t in h['old']]);print('terminal theta,d,w',*[t.str(12)for t in v[-3:]])
        return h,v
    finally:dc.calc8.__globals__['rootsin']=oldm;dc.rootsin=oldr;dc.chosen=oldp
if __name__=='__main__':certify()
