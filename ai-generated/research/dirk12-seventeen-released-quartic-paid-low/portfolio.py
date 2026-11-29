#!/usr/bin/env python3
"""Validate 24 explicit paid low blocks; derive the rational top obstruction for each."""
from interface import Q,Path,json,prod,dot,sc,rr,outside
from collections import Counter

def main():
 d=json.loads(Path(__file__).resolve().with_name('portfolio.json').read_text())
 X,W=(sc(d[k])for k in ('x','w'));assert len(X)==len(set(X))==12 and X[:2]==[0,1]
 assert all(sum(w*x**m for w,x in zip(W,X))==Q(1,m+1) for m in range(12))
 assert all(outside(v.denominator)==1 for v in X+W)
 res=Counter();seen=set();profiles=[]
 for profile in d['profiles']:
  G,J,H=(sc(profile[k])for k in ('G','J','H'))
  assert all(not sum(x**m*g for x,g in zip(X,G)) for m in range(1,9))
  for L in (J,H):assert all(not sum(x**m*g for x,g in zip(X,L)) for m in range(1,8))
  assert all(outside(v.denominator)==1 for v in G+J+H)
  for P,ids in profile['chronologies']:
   assert len(P)==len(set(P))==11 and P[0]==1 and P[-3:]==[4,3,2]
   assert not set(P)&{0} and tuple(P) not in seen;seen.add(tuple(P))
   n=len(P); x=[X[i] for i in P];w=[W[i] for i in P];y=[1-q for q in x];g=[G[i] for i in P];j=[J[i]for i in P];h=[H[i] for i in P]
   v=(j[1]/g[1]-j[2]/g[2])/(y[1]-y[2]);u=j[1]/g[1]-v*y[1]
   assert j==[(u+v*z)*q for z,q in zip(y,g)] and h==[z*q/2 for z,q in zip(y,g)]
   profile_mult=u,v
   Wp=[[a*z**k for a,z in zip(w,y)] for k in range(6)]
   vec=[*Wp[:4],g];rhs=[Wp[1],[q/2 for q in Wp[2]],[q/3+t for q,t in zip(Wp[3],g)],[q/4+t for q,t in zip(Wp[4],j)],h]
   K=[sc(profile['rows'][num]) for num in ids]
   for i,r in enumerate(K):
    assert len(r)==i+1 and all(outside(q.denominator)==1 for q in r)
    assert all(dot(r,b[:i+1])==v[i] for b,v in zip(vec,rhs))
   xg=[a*b for a,b in zip(x,g)];A=[];E=[]
   for i in range(n-3):
    pre=[r[:i+1] for r in vec];B=rr(pre,[Q(0)]*5)[1]
    for col in B:A.append((i,dot(col,Wp[4][:i+1]),dot(col,xg[:i+1])))
   F=[[q**(k+1)*prod(q-v for v in x[-3:]) for q in x] for k in range(3)]
   M=[[f[i]*v[k] for i,*v in A] for f in F for k in (0,1)]
   for f in F:
    E+= [sum(f[i]*(dot(r,Wp[4][:i+1])-Wp[5][i]/5) for i,r in enumerate(K)),sum(f[i]*dot(r,xg[:i+1]) for i,r in enumerate(K))]
   rank=rr(M,[Q(0)]*6)[2]; aug=rr([r+[v] for r,v in zip(M,E)],[Q(0)]*6)[2]
   assert (rank,aug)==(5,6);res[(rank,aug)]+=1
  profiles.append((tuple(map(str,profile_mult)),len(profile['chronologies'])))
 assert len(seen)==24 and len(profiles)==4
 print('Geometry:',list(map(str,sorted(X))))
 print('Affine J/G = u+vy, H/G=y/2; ((u,v), multiplicity):',profiles)
 print('Genuine paid full low blocks:',len(seen),'rank/augmented-rank pairs:',dict(res))
if __name__=='__main__':main()
