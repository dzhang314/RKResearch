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
L=[[]];taps=[];gam=[];goods=[];ds=[]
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
    assert not any(u);goods.append(qq)
   gam.append(den);taps.append([dot(row,v)for row in AA]);L[n].append(len(gam)-1)
 print('checked through true size',n,len(L[n]),flush=True)
assert any(ds)
ids=[]
for j,col in enumerate(goods):
 test=ids+[col]
 if invmat([[dot(u,v)for v in test]for u in test],[zero]*len(test),True):
  ids.append(col)
 if len(ids)==4:break
assert len(ids)==4
print('size-seven band determinant',invmat(ids,[zero]*4,True),flush=True)
print('exact 8-stage true bank at normalized clocks 0,1/4,1/2,3/4,1,1,-1,r. Scaling sets arbitrary generic pair of distinct copies (a,b)=a(1,r).')
# Explicit real exceptional set for this exact construction + chosen individual witnesses.
dband=invmat(ids,[zero]*4,True);dM=invmat(M,[zero]*7,True);w6=next(v for v in ds if v)
def factors(a):
 return sorted(set(str(f.monic().as_expr())for f,e in a.factor_list()[1]))
print('dirty amplitude poles',factors(g.denom),'nonzero sixth-grade coefficient',w6)
print('8-feature determinant',sy.factor(dV.as_expr()),'7-feature determinant',sy.factor(dM.as_expr()))
print('chosen size-seven minor',sy.factor(dband.as_expr()),'chosen size-six coefficient',sy.factor(w6.as_expr()))
denoms=set()
for u in [*[h for row in AA+D for h in row],dM,dV,dband,w6,g]:denoms.update(factors(u.denom))
numzero=set()
for u in [r,r-1,dM,dV,dband,w6,f1-f0]:numzero.update(factors(u.numer))
bad=sorted(denoms|numzero)
print('literal poles (monic irreducibles)',sorted(denoms));print('exceptional factors (monic irreducibles)',bad,flush=True)
def poly(v):
 if not v:return []
 return [str(v[(k,)]if (k,)in v else 0)for k in range(v.degree()+1)]
def coeff(v):return [poly(v.numer),poly(v.denom)]
out=dict(var='r',normalized=True,A=[[coeff(v)for v in row]for row in AA],D=[[coeff(v)for v in row]for row in D],c=[coeff(v)for v in cc],sigma=[coeff(v)for v in S],bad_monic_irreducible_factors=bad,chosen_grade_six_coefficient=coeff(w6),chosen_grade_seven_determinant=coeff(dband))
Path('generic-eight.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
r_sym=sy.Symbol('r');a_poles=set()
for row in AA+D:
 for v in row:a_poles.update(factors(v.denom))
print('actual coefficient poles only',sorted(a_poles))
alternate=[]
for fac in sorted(set(factors(dband.numer))-a_poles):
 test=sy.sympify(fac,locals={'r':r_sym});good=[];idx=[]
 for i,col in enumerate(goods):
  new=good+[col];gram=invmat([[dot(u,v)for v in new]for u in new],[zero]*len(new),True)
  if gram and sy.rem(gram.numer.as_expr(),test,r_sym)!=0:good=new;idx.append(i)
  if len(good)==4:break
 print('at first-minor zero',fac,'true span rank',len(good),'witness size-seven indices',idx,flush=True)
 assert len(good)==4
 mm=invmat(good,[zero]*4,True)
 assert sy.rem(mm.numer.as_expr(),test,r_sym)!=0
 alternate.append((fac,idx,coeff(mm)))
out['full_rank_minor_exceptions_and_replacement_minors']=alternate
out['true_literal_poles_only']=sorted(a_poles)
Path('generic-eight.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
