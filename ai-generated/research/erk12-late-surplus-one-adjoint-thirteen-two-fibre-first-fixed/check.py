"""True first-new-row scalar quartic against both fifth-grade Gaussian means."""
from collections import Counter
from pathlib import Path
import runpy
old=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))
s,p=old['s'],old['p']
q=lambda n,d:n*pow(d%p,-1,p)%p
P=lambda z:q(z*z*(z-2),4)
B=lambda z:(z-2)*P(z)%p
K=lambda z:q(-z*z*(6*z*z-23*z+21),12)
J=lambda z:q(z**3*(3*z*z-15*z+20),48)
def main():
 ct=Counter();fields=[]
 for tt in s['roots']:
  G=[int(s['red'](x)[0]) for x in s['gauss'](tt)];om=dict(zip(G,[5,8,5]))
  for ai in (0,2):
   a=G[ai]
   for hi,H in enumerate(G):
    if H==a:continue
    W=next(x for x in G if x not in (a,H));h=q(H,a);w=q(W,a)
    assert len(set((0,1,2,h,w)))==5
    kp=q(q(-h*h-5*h+14,4),h-2)
    v=q(-om[a]*(1-h)*B(1),om[W]*(w-2)*(w-h))
    m1=q(w*w,2)+2*v;m2=q(w**3,3)+q(4*v,3);m3=q(w**4,4)+(2-w)*v
    m4=(3+h)*m3-(2+3*h)*m2+2*h*m1
    chi=(q(5,4)*(m4-q(w**5,5))+(w*w-q(2,3))*v)%p
    rw=(om[a]*(K(1)-kp*B(1))+om[H]*J(h)+om[W]*(chi-kp*(w-2)*v))%p
    assert rw;ct[(ai,hi)]+=1;fields.append(rw)
 assert len(ct)==4 and set(ct.values())=={5}
 print('All five donors and four Gaussian assignments have unit connecting denominators; all 20 true quartic/fifth-defect mismatches are nonzero.')
 print('Distinct residual numerators at the compatible place:',*sorted(set(fields)))
if __name__=='__main__':main()
