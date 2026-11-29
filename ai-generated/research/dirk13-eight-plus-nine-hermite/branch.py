#!/usr/bin/env python3
from flint import fmpq as Q,fmpq_poly as P
from fractions import Fraction
from pathlib import Path
from itertools import combinations_with_replacement,product
from functools import cache
from math import prod
import json,sys
z=P([0,1]);Z=P();I=P([1]);Q0=Q(0)
def pre():
 import sympy as s
 X,V=s.symbols('X V');A=s.Rational(6,7);B=s.Rational(37,429);u=X-2*V
 f=5*V**2-4*X*V+X*X-A;g=u*u*V*V-B
 res=s.subresultants(f,g,V)
 h=s.Poly(res[-1],X).clear_denoms()[1].primitive()[1]
 assert h.is_irreducible and h.count_roots(2,s.Rational(21,10))==1 and h.count_roots(0,s.oo)==4
 aa,bb=s.Poly(res[-2],V).all_coeffs();v=s.Poly(s.rem(-bb*s.invert(aa,h.as_expr(),X),h.as_expr(),X),X)
 return P(list(map(lambda a:Q(str(a)),reversed(h.all_coeffs())))),P(list(map(lambda a:Q(str(a)),reversed(v.all_coeffs()))))
mod,vr=pre();ur=z-2*vr
def mul(a,b):return (a*b)%mod
def inv(a):
 g,v,w=P(a).xgcd(mod);assert g==1;return v%mod
def div(a,b):return mul(a,inv(b))
def pw(a,n):return P(a)**n%mod
def r(v):return P([Q(v)])
def coeff(v):return list(map(str,P(v).coeffs()))
def dot(a,b):return sum((v*w for v,w in zip(a,b,strict=True)),Z)%mod
def linear(A,b):
 M=[[P(t)for t in row]+[P(z)]for row,z in zip(A,b,strict=True)];piv=[];n=len(A[0])
 for j in range(n):
  i=len(piv);k=next((k for k in range(i,len(M))if M[k][j]),None)
  if k is None:continue
  M[i],M[k]=M[k],M[i];v=inv(M[i][j]);M[i]=[mul(q,v)for q in M[i]]
  for k in range(len(M)):
   if k!=i and (q:=M[k][j]):M[k]=[v-mul(q,w)for v,w in zip(M[k],M[i])]
  piv.append(j)
 if any(row[-1]for row in M[len(piv):]):return None
 ans=[Z]*n
 for i,j in enumerate(piv):ans[j]=M[i][-1]
 return ans
def prodK(xs):
 v=I
 for x in xs:v=mul(x,v)
 return v
def scale(a,d):return [mul(x,d)for x in a]
O=json.loads((Path(__file__).resolve().parent.parent/'dirk13-seventeen-one-exception-bridge/boole-old.json').read_text())
A0,co=[[r(q)for q in row[:8]]for row in O['A'][:8]],list(map(r,O['c'][:8]))
pows=[[pw(xx,j)for xx in co]for j in range(6)]
hh=[dot(row,pows[2])-pw(xx,3)/3 for xx,row in zip(co,A0)]
L=linear(pows+[hh,[mul(q,v)for q,v in zip(co,hh)]],[r(2**j)for j in range(6)]+[Z,Z])
assert L is not None
DD=[[r(v)+Q(row[8])*q for v,q in zip(row[:8],L)]for row in O['decoder']]
# B(X) = X(X-1)(X-3/2). F=B^2, sigma=F'.
Br=z*(z-1)*(z-Q(3,2));F=Br*Br;sig=F.derivative()
def ev(f,x):return P(f)(x)%mod
assert all(r(row[8])==r(sig[j]/sig(2)) for j,row in enumerate(O['decoder']))
for i in (0,5,7):
 assert [ev(P([col[0]for col in rr]),co[i]) for rr in zip(*DD)]==[I if j==i else Z for j in range(8)]
 assert [sum((DD[k][j]*pw(co[i],k+1)/(k+1)for k in range(6)),Z)%mod for j in range(8)]==A0[i]
x=[r('1/4'),(I-vr)/2,(I-ur)/2,r('1/3'),r('2/3'),(I+ur)/2,(I+vr)/2,r('3/4'),I]
assert len({tuple(coeff(q))for q in x+[Z]})==10
wAll=linear([[pw(v,j)for v in [Z,*x]]for j in range(10)],[r(Q(1,j+1))for j in range(10)])
b0=wAll[0];w=wAll[1:];yv=[1-v for v in x];assert all(wAll)
assert all(dot(wAll,[pw(t,j)for t in [Z,*x]])==r(Q(1,j+1))for j in range(14))
B=[ev(Br,v)for v in x];S=[ev(sig,v)for v in x];FF=[ev(F,v)for v in x];assert S[0]
der=[prodK(x[i]-x[j]for j in range(8)if j!=i)for i in range(8)]
ge=mul(w[7],pw(yv[7],3))/6;kk=prodK([ge,der[7],B[7]])
G=[div(kk,mul(d,v))for d,v in zip(der,B[:8])]+[Z]
assert all(dot(G,[mul(v,pw(t,k))for v,t in zip(B,x)])==0 for k in range(7))
Wp=[[mul(w0,pw(yy,j))for w0,yy in zip(w,yv)]for j in range(7)]
N=[[Z]*9 for j in range(9)]
for j in range(7):
 a=yv[7];y=yv[j];g=div(G[j],w[j]);tt=div(g-pw(y,3)/6,mul(a,a-y));d=y/2-div(mul(a,tt),y)
 N[j][j]=d;N[7][j]=div(mul(w[j],tt),w[7]);N[8][j]=div(mul(w[j],y-tt-d),w[8])
N[7][7]=yv[7]/2;N[8][7]=div(mul(w[7],yv[7]/2),w[8])
delta=[q-dot(row,S)for row,q in zip(N,FF)];assert all(not dot(v,delta)for v in Wp[:3])
for i in range(9):N[i][0]+=div(delta[i],S[0])
first=[N[i][0]for i in range(9)]
def tr(a,b):return [dot(col,b)for col in zip(*a)]
def chk(N):
 assert [dot(row,S)for row in N]==FF
 for j in range(3):
  assert tr(N,Wp[j])==[v/(j+1)+(q if j==2 else Z)for v,q in zip(Wp[j+1],G)]
chk(N)
T=[[mul(b,pw(xi,j))for b,xi in zip(B,x)]for j in (0,1,3)] # sigma/B is a true quadratic.
V=[]
for j in range(1,6):
 for l in range(j+3,9):
  si=[j,j+1,j+2,l];D=[[Z]*9 for _ in range(9)];rat=div(S[j],S[0])
  for h in si:
   v=inv(mul(w[h],prodK(yv[h]-yv[k]for k in si if k!=h)));D[h][j]=v;D[h][0]=-mul(rat,v)
  V.append(D)
E=[T0 for T0 in T]
def resp(N):
 u,v=tr(N,Wp[3]),tr(N,G)
 return [dot(k,h)for h in T for k in (u,v)]
rhs=[w for f in T for w in (dot(f,Wp[4])/4,Z)];base=resp(N)
M=list(map(list,zip(*(resp(v)for v in V))));params=linear(M,[t-v for t,v in zip(rhs,base)])
if params is None: print('ORDER11 RESPONSE INCOMPATIBLE',flush=True)
else:
 for v,A in zip(params,V):
  for i in range(9):N[i]=[q+mul(v,k)for q,k in zip(N[i],A[i])]
 assert resp(N)==rhs;chk(N)
def fold(N):
 E=[[pw(a,k)for k in range(6)]for a in x];J=[[pw(a,k+1)/(k+1)for k in range(6)]for a in x]
 AA=[row+[Z]*9 for row in A0]
 for i in range(9):
  er=[J[i][j]-dot(N[i],[v[j]for v in E])for j in range(6)]
  AA.append([dot(er,[v[k]for v in DD])for k in range(8)]+N[i])
 return AA,[b0]+[Z]*7+w
AA,bb=fold(N);cc=co+x
assert [sum(row,Z)for row in AA]==cc and all(not AA[i][j]for i in range(17)for j in range(i+1,17))
@cache
def parts(n,m=1):
 if not n:return [()]
 return [(j,*v)for j in range(m,n+1)for v in parts(n-j,j)]
def main(output='actual17.json'):
 print('degree-eight real field:',coeff(mod),'theta=(u+2v) in (2,21/10), u²<v².')
 print('all 14 scalar moments, genuine eight-old decoder/copy identities, N sigma=F, D1,D2,cubic NB6, and causal first-column correction: checked.')
 print('order-11 6x15 repair:',params is not None,flush=True)
 out=dict(field=coeff(mod),embedding='unique real root in (2,21/10)',A=[[coeff(q)for q in row]for row in AA],b=[coeff(q)for q in bb],c=[coeff(q)for q in cc],first_corrected_column=[coeff(q)for q in first])
 Path(output).write_text(json.dumps(out,separators=(',',':'))+'\n')
 Nn=int(sys.argv[1])if len(sys.argv)>1 else 13;L=[[]];taps=[];gs=[];firstbad=None
 for n in range(1,Nn+1):
  L.append([]);bad=0
  for pa in parts(n-1):
   for lists in product(*[combinations_with_replacement(L[k],pa.count(k))for k in sorted(set(pa))]):
    t=tuple(q for a in lists for q in a);v=[I]*17
    for j in t:v=[mul(a,b)for a,b in zip(v,taps[j])]
    den=n*prod(gs[j]for j in t);err=den*dot(v,bb)-1
    if err:
     bad+=1
     if firstbad is None:firstbad=n,t,coeff(err)
    L[n].append(len(gs));gs.append(den);taps.append([dot(row,v)for row in AA]if n<Nn else None)
  print('grade',n,'pass',len(L[n])-bad,'fail',bad,flush=True)
 print('first actual normalized failure (grade,child indices,ascending degree-eight coefficients):',firstbad,flush=True)
if __name__=='__main__':main()
