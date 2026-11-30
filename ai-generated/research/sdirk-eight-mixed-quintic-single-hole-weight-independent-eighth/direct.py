"""Independent physical reconstruction of complete coefficient arrays on two transverse sections."""
from literal import *
from pathlib import Path

def do(fr,axis,p,v,u):
 xs=[];outs=[];cap=({'starCubic':21,'starNoncubic':42,'arithmetic':91} if axis=='height' else {'starCubic':120,'starNoncubic':120,'arithmetic':296})[fr]
 for i in range(1,cap+50):
  g,s=(1,i) if axis=='height' else (i,0);z=vals(p,v,u,g,s,fr)
  if z is not None:xs.append(i);outs.append(z)
  if len(xs)==cap+3:break
 assert len(xs)==cap+3;B,L=[interp(xs[:-2],[z[j] for z in outs[:-2]],p) for j in (0,1)];assert all((int(B(s)),int(L(s)))==z for z,s in zip(outs,xs))
 if axis=='vertical':
  X=nmod_poly([0,1],p);B,rem=divmod(B,X**(42 if fr=='arithmetic' else 21));assert rem.is_zero() and B[0]
 h,a,b=B.xgcd(L);assert h==1 and a*B+b*L==1;dig=sha256(';'.join(','.join(str(int(v)) for v in a.coeffs()) for a in (B,L,a,b)).encode()).hexdigest();s=f'coefficientwise pair {p} {fr} {axis} {B.degree()} {L.degree()} {dig}';assert s in (Path(__file__).resolve().parent/'full-exact.txt').read_text().splitlines();print('direct literal grid',len(xs),'actual scalar/three-tap holdouts verified;',s,flush=True)
if __name__=='__main__':
 for fr in ('starCubic','starNoncubic','arithmetic'):
  for a in ('height','vertical'):do(fr,a,65521,181,34073)
