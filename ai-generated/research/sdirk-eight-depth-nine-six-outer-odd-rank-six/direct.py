from literal import *
from altjets import audit
from odd_fibres import *
from grid import grid
def run():
 z=inputs();m,w=project(z,True)
 for M in m:audit(M,w)
 rec=json.loads((D/'controls.json').read_text())
 with tempfile.TemporaryDirectory()as tt:
  t=Path(tt);lib=CDLL(str(so.norm.compile_(t,'fnorm')));gd=CDLL(str(so.norm.compile_(t,'grid')))
  for r in rec:
   p=r['p'];y,mm,ww=setup(z,m,w,p)
   for i,M in enumerate(mm):
    raw,d=outer(M,ww,p,lib);assert list(map(dg,raw))==r['raw'][i];x=[grid(gd,M,q,p,rr)for q,rr in zip(ww,raw)];print('independent all padded ordinary scalar grids',p,M.degrees(),x,flush=True)
    if d.degree():
     a,b,ss=method(p,y,M,ww,d,lf.phys);assert enc(d)==r['d']and a==r['s']and b==r['pi'];print('separate seven-probe fourth tap adjugates/clock wedge rather than the primary local cubic',p,flush=True)
if __name__=='__main__':run()
