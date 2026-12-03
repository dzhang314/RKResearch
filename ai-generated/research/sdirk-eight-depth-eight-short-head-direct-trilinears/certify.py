"""Two literal one-sided trilinears eliminate short ratios 1 and 2 over Q, without dividing a slope."""
from pathlib import Path
import argparse,json
from math import factorial,gcd,lcm
from functools import reduce
from flint import fmpz_mpoly_ctx as Ctx,fmpz_poly as Z,fmpq_poly as Q
C=Ctx.get(('g','v'));g,v=C.gens();one=C.constant(1);zero=one-1
def head(u):return [2*g*g*u*u*(u-1),-2*g*u*(2*u-1)*(u-2),2*(u-1)**2*(u-2)]
def read(u,v,word):
 f=head(u)
 for op in word:
  z=[zero]*(len(f)+1)
  for i,a in enumerate(f):
   if op is None:z[i]-=g*a;z[i+1]+=a
   else:n,d=op;z[i]-=n*a;z[i+1]+=d*(i+1)*a
  f=z
 return sum(a*b*(40320//factorial(i+j+1))for i,a in enumerate(f)for j,b in enumerate([one] if v is None else head(v)))
def raw(k,u,v):
 # Only the earlier one of the two singleton head clocks is substituted.
 a,b=([4,5] if k==3 else [3,4]);M=read(u,v,[None]*3);D=read(u,v,[None]*2)
 oneMark=lambda t:read(u,v,[(0,1) if j==t else None for j in (3,4,5)])
 A,B=oneMark(a),oneMark(b)
 def flag(early,late):
  w=[None]*5
  if early:w[a-3]=(A,D)
  if late:w[6-4]=(1-g*(1+2*v),1);w[7-4]=(1-g*(1+v),1)
  return read(u,None,w)
 H=flag(False,False)*flag(True,True)-flag(True,False)*flag(False,True)
 return M,D,A,B,H
def coeffs(p):
 z=p.to_dict()
 return [Z([z.get((i,j),0)for i in range(p.degrees()[0]+1)])for j in range(p.degrees()[1]+1)]
def lift(xs):return C.from_dict({(i,j):a for j,p in enumerate(xs)for i,a in enumerate(p)if a})
def interp(xs):
 a=Q();b=Q(1)
 for k in range(len(xs)):
  a+=xs[0]*b;xs=[y-x for x,y in zip(xs,xs[1:])]
  if not any(xs):break
  b*=Q([-k-1,1]);b/=k+1
 assert a.denom()==1
 return a.numer()
def bez(M,F):
 md,m=M.degrees();fd,n=F.degrees();raw=M.resultant(F,1);R=coeffs(raw)[0];f,h=coeffs(M),coeffs(F)
 vals=[]
 for a in range(1,md*n+fd*m+3):
  x,y=Z([j(a)for j in f]),Z([j(a)for j in h]);assert x.degree()==m and y.degree()==n
  d,u,v=Q(x).xgcd(Q(y));assert d==1 and R(a)==x.resultant(y)!=0
  u*=R(a);v*=R(a);assert u.denom()==v.denom()==1
  vals.append([int(u[i])for i in range(n)]+[int(v[i])for i in range(m)])
 ps=[interp(list(x))for x in zip(*vals)]
 p,q=lift(ps[:n]),lift(ps[n:]);assert M*p+F*q==raw
 return R,p,q
def ints(p):return list(map(int,p))
def rep(p):return [ints(x)for x in coeffs(p)]
def arm(short):
 M,D,A,B,F=raw(3,short,v);h,d,a,b,H=raw(5,v,short)
 # Literal switch of original clock to the reflected Y=I-C.
 assert h==M and D==d and (a,b)==(D-B,D-A)
 R,L,P=bez(M,F);S,J,T=bez(M,H)
 U,V=R//abs(R.content()),S//abs(S.content())
 common=U.gcd(V);order={1:30,2:45}[short];assert common==Z([0]*order+[1])
 d,alpha,beta=Q(U//common).xgcd(Q(V//common));assert d==1
 aa=lcm(int(alpha.denom()),int(beta.denom()));alpha,beta=(aa*alpha).numer(),(aa*beta).numer()
 assert U*alpha+V*beta==aa*common
 c,e=abs(int(R.content())),abs(int(S.content()));dd=lcm(c,e)
 l,r=lift([alpha*(dd//c)]),lift([beta*(dd//e)])
 X,Y,Z0=l*L+r*J,l*P,r*T
 size=aa*dd;allc=reduce(gcd,[int(x) for f in (X,Y,Z0)for x in f.to_dict().values()],size)
 X,Y,Z0=X//allc,Y//allc,Z0//allc;size//=allc
 assert M*X+F*Y+H*Z0==size*g**order and size>0
 print('short',short,'original (g,v)-degrees',M.degrees(),F.degrees(),H.degrees(),'; padded v-resultant g-degrees',R.degree(),S.degree(),'; primitive gcd g^'+str(order))
 print('short',short,'integer two-resultant Bezout bits',aa.bit_length(),'; single raw three-input identity scalar bits',size.bit_length(),'; multiplier degrees',X.degrees(),Y.degrees(),Z0.degrees())
 return {'short':short,'gPower':order,'M':rep(M),'F':rep(F),'H':rep(H),'R':ints(R),'S':ints(S),'alpha':ints(alpha),'beta':ints(beta),'c':aa,'U':rep(X),'V':rep(Y),'W':rep(Z0),'target':size}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');args=ap.parse_args()
 rows=[arm(k)for k in [1,2]];f=Path(__file__).with_name('witness.json');s=json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n'
 if args.emit:f.write_text(s)
 else:assert f.read_text()==s
 print('Both orientations and zero mass slopes retained; both original integral target identities verified coefficient by coefficient.')
if __name__=='__main__':main()
