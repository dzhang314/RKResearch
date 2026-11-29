"""Exact all-six-branch physical cross-ratio obstruction for one additional stage."""
from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'erk11-seventeen-released-twelfth'));sys.path.insert(0,str(here.parent/'erk11-seventeen-third-beta-gate'))
from moving import Z,O,rat,add,neg,mul,inv,norm,trim,padd,pneg,pmul,pscale,pqrem,pgcd,sgn
from math import factorial,prod
F=json.loads((here.parent/'erk11-seventeen-third-beta-gate/literal.json').read_text());K=lambda q:norm(q[:8],q[8]);L=lambda v:trim([K(x)for x in v]);m=L(F['modulus_ascending']);assert len(m)==7
unit=lambda a:pgcd(a,m)==[O]
def lm(a,b):
 p=pmul(a,b);return pqrem(p,m)[1]if len(p)>=7 else p
def li(a):
 r,s=m,a;g,h=[],[O]
 while s:q,rr=pqrem(r,s);r,s=s,rr;g,h=h,padd(g,pneg(pmul(q,h)))
 assert len(r)==1;return pqrem(pscale(g,inv(r[0])),m)[1]
def powr(a,k):
 p=[O]
 for _ in range(k):p=lm(a,p)
 return p
def ssum(v):
 t=[]
 for q in v:t=padd(t,q)
 return t
def dot(v,w):return ssum(lm(a,b)for a,b in zip(v,w))
A=[[L(q)for q in row]for row in F['A']];w=list(map(L,F['w']));c=[ssum(row)for row in A]
assert all(not w[k]for k in range(1,6)) and c[8]==c[9] and c[13]==[O] and unit(w[13])
for k,expected in [(2,[1]),(3,[1,2]),(4,[1,2,3,4,5])]:
 d=[padd(pscale(dot(row,[powr(z,k-1)for z in c]),rat(k)),pneg(powr(x,k)))for x,row in zip(c,A)]
 assert [j for j,z in enumerate(d) if z]==expected and all(unit(z)for z in d if z)
d=[padd(pscale(dot(row,[powr(z,4)for z in c]),rat(5)),pneg(powr(x,5)))for x,row in zip(c,A)]
assert all(not z for z in d[11:]) and all(unit(d[z])for z in (6,7)) and all(unit(w[z])for z in (6,7))
for i in range(3):assert not ssum(lm(lm(wi,di),powr(zi,i))for wi,di,zi in zip(w,d,c))
ids=[0,6,7,8,10,11,12,13];sites=[c[j]for j in ids];assert all(unit(padd(a,pneg(b)))for i,a in enumerate(sites)for b in sites[i+1:]);assert all(unit(padd(c[i],pneg(c[j])))for i in range(1,6)for j in ids)
def W(i):
 cc=sites[i];p=[[O]];d=[O]
 for j,x in enumerate(sites):
  if j==i:continue
  pp=[[] for q in range(len(p)+1)]
  for h,q in enumerate(p):pp[h]=padd(pp[h],pneg(lm(x,q)));pp[h+1]=padd(pp[h+1],q)
  p=pp;d=lm(d,padd(cc,pneg(x)))
 return lm(li(d),ssum(pscale(cj,rat(1,(h+1)*(h+2)*(h+3)))for h,cj in enumerate(p)))
q7,q8=W(1),W(2);bad=padd(lm(q7,w[7]),pneg(lm(q8,w[6])));assert unit(bad)
print('Exact low bush-defect supports 2; 2,3; 2,3,4,5,6. All needed entries units.')
print('Fifth defect and its first two clock powers killed by rho3; singleton entries 7,8 and both rho3 weights units.')
print('Eight old effective scalar sites pairwise distinct on every branch. q7*rho3_8−q8*rho3_7 is a unit modulo the common sextic.')
