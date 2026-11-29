import sympy as S
from fractions import Fraction as Q
from math import prod
from functools import cache
from itertools import combinations_with_replacement,product
from pathlib import Path
import json
x=S.symbols('x');p=S.Poly(33*x**4-132*x**3+168*x**2-72*x+8,x);K=S.QQ.algebraic_field(S.CRootOf(p,0));k=lambda q:K.convert(S.Rational(str(q)))
O,I=K.zero,K.one;z=K.unit
def dot(a,b):return sum((v*w for v,w in zip(a,b,strict=True)),O)
def lin(A,b,det=False):
 M=[list(r)+[q]for r,q in zip(A,b)];m=len(M);n=len(A[0]);piv=[];dd=I
 for j in range(n):
  i=len(piv);h=next((l for l in range(i,m)if M[l][j]),None)
  if h is None:continue
  if h!=i:M[i],M[h]=M[h],M[i];dd=-dd
  v=M[i][j];dd*=v;M[i]=[t/v for t in M[i]]
  for h in range(m):
   if h!=i and (v:=M[h][j]):M[h]=[t-v*w for t,w in zip(M[h],M[i])]
  piv.append(j)
 if det:return dd if len(piv)==n else O
 if any(r[-1] for r in M[len(piv):]):return None
 w=[O]*n
 for i,j in enumerate(piv):w[j]=M[i][-1]
 return w
def val(C,x):return sum((q*x**i for i,q in enumerate(C)),O)
def show(q):return str(K.to_sympy(q)).replace('CRootOf(33*x**4 - 132*x**3 + 168*x**2 - 72*x + 8, 0)','z')
def coeff(q):return [str(e) for e in reversed(q.to_list())]
def main():
 D=Path(__file__).resolve().parent.parent/'dirk13-seventeen-one-exception-bridge/boole-old.json'
 L=json.loads(D.read_text());A=[[k(v)for v in r[:6]]for r in L['A'][:6]];c=[k(v)for v in L['c'][:6]]
 h=[dot(r,[x**2 for x in c])-u**3/k(3) for u,r in zip(c,A)]
 def mode(power,flag,degree):
  T=[(dot(r,([x**power for x in c]if flag==0 else [q*x**power for q,x in zip(h,c)]))-(u**(power+1)/k(power+1)if flag==0 else O))/g for r,u,g in zip(A,c,h) if g]
  return lin([[u**j for j in range(degree+1)]for u,g in zip(c,h)if g],T)
 H,ell,ko,mo=mode(3,0,1),mode(0,1,1),mode(4,0,2),mode(1,1,2)
 assert all(q is not None for q in (H,ell,ko,mo))
 for s in map(k,(-1,2,-2,3)):
  def cons(g):
   cc=[*c,s,z];hh=[*h,g,O];M=[[u**j for u in cc]for j in range(6)]+[[v*u**j for v,u in zip(hh,cc)]for j in range(3)]
   b=[z**(j+1)/k(j+1)for j in range(6)]+[O]*3
   return M,b
  def f(g):
   M,b=cons(g);return lin([r+[t]for r,t in zip(M,b)],[O]*9,True)
  a,b=f(O), f(I)
  if a==b:continue
  g=-a/(b-a);assert f(g)==O
  c2=c+[s];h2=h+[g]
  T=[[u**j for u in c2]for j in range(5)]+[h2,[q*u for q,u in zip(h2,c2)]]
  target=[s,s*s/k(2),s**3/k(3)+g,s**4/k(4)+val(H,s)*g,s**5/k(5)+val(ko,s)*g,val(ell,s)*g,val(mo,s)*g]
  dirty=lin(T,target);pure=lin(*cons(g))
  if dirty is None or pure is None:continue
  u=k(2)-z;Y=[*c2,z,u];hh=[*h2,O,O];M=[[xx**j for xx in Y]for j in range(6)]+[[w*xx**j for w,xx in zip(hh,Y)]for j in range(3)]
  if not lin(M,[O]*9,True):continue
  pu=lin(M,[u**(j+1)/k(j+1)for j in range(6)]+[O]*3)
  DD=[]
  for i in range(6):DD.append(lin(M,[I if j==i else O for j in range(9)]))
  AA=[r+[O]*3 for r in A]+[dirty+[O]*2,pure+[O],pu]
  assert [sum(r,O)for r in AA]==Y
  for ii in (0,5,7,8):
   assert [val([r[j]for r in DD],Y[ii])for j in range(9)]==[I if j==ii else O for j in range(9)]
   assert [sum((r[j]*Y[ii]**(l+1)/k(l+1)for l,r in enumerate(DD)),O)for j in range(9)]==AA[ii]
  @cache
  def parts(n,m=1):return [()]if n==0 else [(i,*v)for i in range(m,n+1)for v in parts(n-i,i)]
  levels=[[]];ts=[];ga=[];pfs=[]
  for n in range(1,8):
   levels.append([])
   for P in parts(n-1):
    Sm=[combinations_with_replacement(levels[j],P.count(j))for j in sorted(set(P))]
    for Y0 in product(*Sm):
     t=tuple(j for b in Y0 for j in b);v=[prod((ts[j][i] for j in t),start=I)for i in range(9)];gg=n*prod(ga[j]for j in t);f=k(Q(n,gg));dec=[dot(r,v)for r in DD]
     if n<=6:assert dec==[f if j==n-1 else O for j in range(6)]
     assert all(v[i]==f*Y[i]**(n-1)for i in (0,5,7,8))
     ga.append(gg);ts.append([dot(r,v)for r in AA]);levels[n].append(len(ts)-1)
  print('nine true old rows; normalized abscissae 0,1/4,1/2,3/4,1,1,',show(s),',z,2-z; z is least real root of',p.as_expr())
  print('dirty cubic',coeff(g),'decoder/integral copy checks and all 85 rooted vectors through size 7 passed.')
  assert p.is_irreducible and p.count_roots(0,S.Rational(1,4))==1 and p.count_roots(-S.oo,0)==0
  print('four real conjugates; embedding z in (0,1/4); physical copy clocks 1/2, z/2, 1-z/2.')
  out=dict(field=str(p.as_expr()),embedding='least real root',coefficients='ascending powers of z',normalized_scale='1/2',A=[[coeff(q)for q in r]for r in AA],D=[[coeff(q)for q in r]for r in DD],c=[coeff(q)for q in Y]);import sys
  Path(sys.argv[1] if len(sys.argv)>1 else 'changed-bank.json').write_text(json.dumps(out,separators=(',',':'))+'\n');return
 raise Exception('no bank')
if __name__=='__main__':main()
