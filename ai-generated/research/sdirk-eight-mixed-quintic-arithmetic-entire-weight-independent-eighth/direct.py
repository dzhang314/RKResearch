from run import *
from directclock import build,gh
from fourthbound import uni
def trials(R):
 A,B=(2+2*v)%p,(3+4*v)%p;iv=lambda n:pow(int(n)%p,-1,p);H=NP([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)],p)*iv(-4*iv(3)+2*(A+B)-2*A*B);count=0
 for g,s in [(n+2,13+7*n) for n in range(25)]:
  t,c=(1-g)%p,(1-(1+u)*g)%p;ga,gb,gs=[g*z%p for z in (A,B,s)]
  if len({t,c,ga,gb,gs})<5 or not int(H(s)):continue
  pad=g**4*(s-A)**2*(s-B)**2*(t-ga)*(t-gb)*(c-ga)*(c-gb)*(t-gs)*(c-gs)
  ys=[];qs=[];zs=[]
  for y in range(100):
   if g*y%p in (t,c,ga,gb,gs):continue
   W,q,h5,j,d,hs=gh.vectors(p,v,u,g,s,y,True)
   if not d:break
   h=gh.det(*W[:3])*iv(pad);m=gh.det(W[0],W[2],W[4]);ys.append(y);qs.append(q);zs.append(gh.fixed(h,m,3,3,p))
   if len(ys)==25:break
  if len(ys)<25:continue
  z=gh.fixed(gh.ip(ys,qs,2,p),gh.ip(ys,zs,21,p),2,21,p);assert int(R(iv(g),s))*pow(g,420,p)%p==z;count+=1
 assert count>=20;print('literal unpadded W0,W2,W5 companion: direct fifth/terminal measurements and fixed resultant holdouts on',count,'diagonal/fourth sections',flush=True)
if __name__=='__main__':
 AA,BB=build(p,v,u);_,_,H,rem,_=support_from_reconstructed(AA,BB);R=raw();trials(R)
 # Independent complete elimination: native FLINT multivariate subresultant, not radix-two grids.
 z=uni(R.resultant(AA,1),p);g=rem.gcd(z);assert (z.degree(),H.gcd(z).degree(),g.degree())==(47301,2577,2169)
 ff=sorted([a for a,e in g.factor()[1]],key=lambda a:(a.degree(),tuple(map(int,a.coeffs()))));print('native complete resultant degree 47301, reduced residual height degree 2169, with',len(ff),'distinct factors',flush=True)
 residual(AA,BB,ff,True);finish()
