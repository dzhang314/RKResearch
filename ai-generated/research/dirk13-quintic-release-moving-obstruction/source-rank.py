import sympy as sy
from sympy import QQ
from sympy.polys.fields import field
from fractions import Fraction as F
import json
from pathlib import Path
from itertools import product,combinations_with_replacement
from math import prod
from functools import cache
K,r=field("r",QQ);one=K.one;zero=K.zero
def q(x):return K(QQ.from_sympy(sy.Rational(str(x))))
def pw(v,k):return one if k==0 else v**k
def dot(p,z):return sum((a*b for a,b in zip(p,z)),zero)
def invmat(A,b,det=False):
 n=len(A);m=len(A[0]);T=[u[:]+[v]for u,v in zip(A,b)];d=one;k=0;piv=[]
 for j in range(m):
  h=next((l for l in range(k,n)if T[l][j]),None)
  if h is None:continue
  if k!=h:T[k],T[h]=T[h],T[k];d=-d
  v=T[k][j];d*=v;T[k]=[t/v for t in T[k]]
  for h in range(n):
   if h!=k and (v:=T[h][j]):T[h]=[a-v*b for a,b in zip(T[h],T[k])]
  piv.append(j);k+=1
  if k==n:break
 if det:return d if k==m else zero
 if any(row[-1]for row in T[k:]):return None
 u=[zero]*m
 for i,j in enumerate(piv):u[j]=T[i][-1]
 return u
def ev(p,x):return sum((t*pw(x,i) for i,t in enumerate(p)),zero)
DOC=Path(__file__).resolve().parent.parent/'dirk13-seventeen-one-exception-bridge/boole-old.json'
o=json.loads(DOC.read_text());A=[[q(v)for v in row[:6]]for row in o['A'][:6]];c=list(map(q,o['c'][:6]))
h=[dot(row,[v*v for v in c])-x**3/3 for x,row in zip(c,A)]
def mode(k,flag,n):
 mm=[(dot(row,[t*((v if flag else one))for t,v in zip([pw(z,k) for z in c],h)])-(x**(k+1)/(k+1)if not flag else zero))/u for row,x,u in zip(A,c,h)if u]
 return invmat([[pw(x,j) for j in range(n+1)]for x,u in zip(c,h)if u],mm)
h0,l0,k0,m0=mode(3,False,1),mode(0,True,1),mode(4,False,2),mode(1,True,2)
t=q(-1)
def raw(g):
 cc=c+[t,r];hi=h+[g,zero];U=[[pw(v,j) for v in cc]for j in range(6)]+[[vv*pw(xx,j) for vv,xx in zip(hi,cc)]for j in range(3)]
 target=[r**(j+1)/(j+1)for j in range(6)]+[zero]*3
 return U,target
def aug(g):
 U,b=raw(g);return invmat([row+[v]for row,v in zip(U,b)],[zero]*9,True)
f0,f1=aug(zero),aug(one);g=-f0/(f1-f0);U,b=raw(g)
print('dirty amplitude',g,flush=True)
B8=[pw(r,j) for j in range(6)];pure=invmat(U,b);assert pure is not None
V=U[:8];dV=invmat(V,[zero]*8,True);print('dual-feature determinant',dV,flush=True)
cc=c+[t,r];hh=h+[g,zero];M=[[pw(v,j) for v in cc[:7]]for j in range(5)]+[hh[:7],[z*v for z,v in zip(cc[:7],hh[:7])]]
val=[t,t**2/2,t**3/3+g,t**4/4+g*ev(h0,t),t**5/5+g*ev(k0,t),g*ev(l0,t),g*ev(m0,t)]
dirty=invmat(M,val);print('dirty-feature determinant',invmat(M,[zero]*7,True),flush=True)
AA=[row+[zero]*2 for row in A]+[dirty+[zero],pure]
D=[invmat(V,[one if i==j else zero for j in range(8)])for i in range(6)]
for i in (0,5,7):
 assert [ev([row[j] for row in D],cc[i]) for j in range(8)]==[one if i==j else zero for j in range(8)]
 assert [sum((ro[j]*cc[i]**(k+1)/(k+1)for k,ro in enumerate(D)),zero)for j in range(8)]==AA[i]
assert [sum(row,zero)for row in AA]==cc
# sigma = derivative of [x(x-1)(x-r)]² and general true size-six discrepancy.
Bp=[zero,r,-1-r,one];FF=[sum((Bp[i]*Bp[j]for i in range(4)for j in range(4)if i+j==k),zero)for k in range(7)];S=[(i+1)*FF[i+1]for i in range(6)]
@cache
def parts(n,k=1):return [()]if not n else [(j,*p)for j in range(k,n+1)for p in parts(n-j,j)]
L=[[]];taps=[];gam=[];goods=[];ds=[];extra=[];nun=[];raw7=[];met7=[]
for n in range(1,8):
 L.append([])
 for p in parts(n-1):
  for tt in product(*[combinations_with_replacement(L[k],p.count(k))for k in sorted(set(p))]):
   tree=[j for ts in tt for j in ts];den=n*prod(gam[j]for j in tree);v=[prod([taps[j][i]for j in tree],start=one)for i in range(8)]
   coef=q(F(n,den));assert all(v[i]==coef*pw(cc[i],n-1)for i in (0,5,7))
   dif=[(coef if k==n-1 else zero)-(dot(ro,v)if k<6 else zero)for k,ro in enumerate([*D,[zero]*8])]
   if n<=5:assert not any(dif)
   if n==6:
    aa=dif[5]/6;assert dif[:6]==[aa*s for s in S];ds.append(aa)
   if n==7:
    u=dif[:];qq=[zero]*4
    for k in range(3,-1,-1):
     qq[k]=u[k+3]
     for i,bv in enumerate(Bp):u[k+i]-=qq[k]*bv
    assert not any(u);raw7.append((v,coef));met7.append(q(F(6,gam[tree[0]])) if len(tree)==1 else zero);goods.append(qq);extra.append(ds[L[6].index(tree[0])]if len(tree)==1 else zero);nun.append(len(tree)!=1)
   gam.append(den);taps.append([dot(row,v)for row in AA]);L[n].append(len(gam)-1)
 print('checked through true size',n,len(L[n]),flush=True)
R=sy.Symbol('r');facs=[3*R+5,170*R**2-165*R+36]

def lift(j,k):
 v,f=raw7[j];v=[x*pw(c0,k)for x,c0 in zip(v,cc)];V=[-dot(row,v)for row in D]+[zero]*(k+1);V[-1]+=f;qq=[zero]*(k+4)
 for i in reversed(range(k+4)):
  qq[i]=V[i+3]
  for l,b0 in enumerate(Bp):V[i+l]-=qq[i]*b0
 assert not any(V);return qq

def rankcols(cols,fac):
 F0=QQ.alg_field_from_poly(sy.Poly(fac,R,domain=QQ)) if sy.degree(fac)>1 else None
 if F0:
  aa0=F0.unit;Z=F0.zero
 else:
  aa0=QQ(-5,3);Z=QQ.zero
 def eval0(x):
  def pol(p):
   z=Z
   for j in sy.Poly(p,R,domain=QQ).all_coeffs():z=z*aa0+QQ.from_sympy(j)
   return z
  return pol(x.numer.as_expr())/pol(x.denom.as_expr())
 basis=[];ii=[]
 for j,(lab,vec) in enumerate(cols):
  v=[eval0(t)for t in vec]
  for b,piv in basis:
   if v[piv]:z=v[piv];v=[a-z*k for a,k in zip(v,b)]
  p=next((i for i,a in enumerate(v)if a),None)
  if p is None:continue
  z=v[p];basis.append(([a/z for a in v],p));ii.append(lab)
 return ii
for fac in facs:
 print(fac,'full tagged exact rank',rankcols([(i,v+[a,eta])for i,(v,a,eta)in enumerate(zip(goods,extra,met7))],fac),flush=True)
 for kmax in range(4):
  vs=[((k,j),lift(j,k)+[zero]*(kmax-k))for k in range(kmax+1)for j in range(48)if nun[j]]
  print('pure lifts',kmax,rankcols(vs,fac),flush=True)
# Assert the exact rank dimensions; the special outer rows determine the effective fourth factor.
for i,fac in enumerate(facs):
 assert len(rankcols([(j,v+[a,eta])for j,(v,a,eta)in enumerate(zip(goods,extra,met7))],fac))==5
 for k in range(4):
  cols=[((l,j),lift(j,l)+[zero]*(k-l))for l in range(k+1)for j in range(48)if nun[j]]
  assert len(rankcols(cols,fac))==([3,4,5,6] if i==0 else [3,5,6,7])[k]
assert h==[zero,q(F(1,384)),q(F(-1,48)),q(F(1,128)),q(F(-1,84)),zero]
print('All asserted source ranks passed. Four fixed cubic dirty amplitudes nonzero; the fifth vanishes at the single admissible ratio −5/3.')
def special(v):return sy.cancel(v.as_expr()).subs(R,sy.Rational(-5,3))
ep=[special(ev([D[k][i]for k in range(6)],t))for i in range(8)]
tes=[special(AA[6][i]-sum((t**(k+1)*D[k][i]/(k+1)for k in range(6)),zero)-q(F(71,264))*D[5][i])for i in range(8)]
assert ep==[int(i==6)for i in range(8)] and not any(tes)
assert special(ev(S,t))==0 and special(ev(FF,t))==sy.Rational(16,9)
print('Normalized tilted physical row agrees on all eight columns; sigma(-1)=0, F(-1)=16/9.')
