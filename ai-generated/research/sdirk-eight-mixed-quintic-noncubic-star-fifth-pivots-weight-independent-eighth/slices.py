from noncubic import *
from flint import fmpq_poly,fmpz_poly
def nf(a):
 h=phi.resultant(a,0);d=h.to_dict();f=fmpq_poly([d.get((0,i,0,0,0),0) for i in range(h.degrees()[1]+1)]).numer();return f//f.content()
@lru_cache(None)
def prep():
 fs,g,others=noncubic();gs=dict(g);S,T,Hq,Ef,ds,hF,N4,Qi=others;s=p;y=(3*s-1)/2;U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;e=X*X-4*X+2;H=(6-18*X+9*X*X-X**3)/8;l=2*(X-3)*L%e;D=div(L-l*H,e);second=Q(4,3)*(5-s)*at(D,y)+at(l,y);quad=8*gs['V']-Ef;rs=[]
 for i,j in ((0,1),(0,2),(1,2)):
  q,ee=pay(rd(fs[i].resultant(fs[j],2)),g);print('original guarded derivative-free ν resultants',i,j,q.degrees(),ee,flush=True);rs.append(q)
 return fs,rs,[second,quad],g,others
