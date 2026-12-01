"""Literal rooted-word clock and tap control; independent cardinal inversion of the pooled original sites."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import prod
from flint import nmod_poly as F,fq_default_ctx as FF
import json
D=Path(__file__).resolve().parent;lit=SourceFileLoader('cleanCollisionLit',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();r=json.loads((D/'controls.json').read_text())
def cards(p,sites,mom):
 X=F([0,1],p);h=[]
 for k in sites:
  P=prod((X-j for j in sites if j!=k),start=F([1],p));d=pow(int(P(k)),-1,p);h.append(d*sum(int(c)*mom(i)for i,c in enumerate(P))%p)
 return h
def main(p,v,g,cs,expect,res):
 K=FF(p,1);P,C,T,G=lit.pegs(K,K(v),K(g),False);x=-G[0]/G[1];xv=int(x)
 assert cs==[g*(1+v)%p,g*(1+2*v)%p]+[int(a(x)/b(x))for a,b in C]+[(1-g)%p]
 gg=P([K(g)]);N=[[]];rows=[];head=[g]+cs[:4]
 for j in range(5):
  def mom(t):return int(sum((a*lit.rd(gg,'C'*t+'N'*(4-j)+w)for w,a in T),P.zero())(x))
  a=cards(p,head[:j+1],mom);rows.append(a)
  if j:N.append([((rows[j-1][k]-sum(a[h]*N[h][k]for h in range(k+1,j)))*pow(a[j],-1,p))%p for k in range(j)])
 n=[a[0]for a in N[1:]];assert n==expect
 val=[]
 for i in range(6):
  c=cs[i];sing=(2-4*g-c)%p;xs=cs+[sing];bs=cards(p,xs,lambda j:pow(j+1,-1,p));hs=[b*n[j]%p if j<4 and j!=i else None for j,b in enumerate(bs)];missing=[j for j,h in enumerate(hs)if h is None];known=[j for j,h in enumerate(hs)if h is not None]
  ht=cards(p,[xs[j]for j in missing],lambda q:-sum(hs[j]*xs[j]**q for j in known));h=dict(zip(missing,ht));h.update({j:hs[j]for j in known})
  if i>3:val.append(['grade4',sum(xs[j]**4*h[j]for j in range(8))%p]);continue
  s=c*sing%p;rt=cs[-1];D0=(1+(rt-c)*(rt-sing)*pow(g*g,-1,p))%p
  v0=h[6]*pow(bs[6],-1,p)%p;v1=h[7]*pow(bs[7],-1,p)%p
  # Two-point interpolation through (rt,beta*n*) and (sing,n_sing).
  vi=(D0*v0*(c-sing)*pow(rt-sing,-1,p)+v1*(c-rt)*pow(sing-rt,-1,p))%p
  split=(h[i]-bs[i]*n[i])*pow(vi-n[i],-1,p)%p
  b=bs+[split];b[i]=(b[i]-split)%p;xx=xs+[c];tap=n+[h[j]*pow(bs[j],-1,p)%p for j in (4,5,6,7)]+[vi]
  assert all(sum(b[j]*xx[j]**k for j in range(9))%p==pow(k+1,-1,p)for k in range(8))
  assert all(sum(b[j]*tap[j]*xx[j]**k for j in range(9))%p==0 for k in range(5))
  val.append(['split',(vi-n[i])%p,split,b[i],*[sum(b[j]*tap[j]**2*xx[j]**k for j in range(9))%p for k in (0,1)]])
 assert val==res;print('literal word and individual cardinal check',p,'short ratio',xv,'six residues',val)
for record in r['places']:main(*record)
for p,u,w in r['units']:assert F(u,p).gcd(F(w,p)).is_one()
print('two independent complete places; no singleton or coincident output weights identified')
