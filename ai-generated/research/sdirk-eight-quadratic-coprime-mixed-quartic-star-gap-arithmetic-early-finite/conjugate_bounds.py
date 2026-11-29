from blowups import *
from sympy import sqrt_mod
def norm_front():
 p=placement(2)[-1];q=placement(3)[-1];cp=conj(p,3);assert scalar(rv(cp))==scalar(q);n=scalar(rv(p*cp));assert n.degrees()[3]==0;return p,n
if __name__=='__main__':
 F,N=norm_front();R=save_pair(0);ans=total(dz(N),dz(R),k=125);print('exact rational norm fourth-cap for both early orientations',F.degrees()[1:3],N.degrees()[1:3],ans,flush=True)
 for p in (65537,65521):
  V=int(sqrt_mod(2,p));aa=[modproj(F,R,p,a,'arithEarlySixth2') for a in (V,-V)];assert sum(z.degree() for z in aa)==ans;print('complete two conjugate primary grades',p,[(a,z.degree()) for a,z in zip((V,-V),aa)],flush=True)
