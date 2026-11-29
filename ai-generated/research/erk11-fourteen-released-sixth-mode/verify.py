"""Reconstruct the released-mode tableau over the real biquadratic field and audit exact gates."""
from taps import *
from functools import cache
from math import isqrt
from pathlib import Path
import json
def key(k):return [[str(v.u),str(v.v)]for v in (k.a,k.b)]
def sparse(M):
 p=ech(M);n=len(M[0])-1;assert n not in p
 w=[N(0)]*n
 for j in sorted(p,reverse=True):w[j]=p[j][-1]-dot(p[j][j+1:n],w[j+1:])
 return w
def root(s):return N(K(Q(6091633,998708606280),Q(s,1997417212560)))
def check(s,write=False):
 h=root(s);assert h*h-Q(6091633,499354303140)*h+Q(178891,7382454017621760)==0
 A,sites,qs,L=setup(h);d,r,C,eq=linear(A,sites,qs)
 assert len(d)==15 and all(L[1:])
 R=calc(A,7)
 for n,grade,expected in [(11,6,11),(12,6,11),(13,7,13),(14,7,13)]:
  I=[i for i in range(len(R))if S[i]<=grade and (grade==6 or all(S[j]<=5 for j in T[i]))]
  M=[R[i][:n]for i in I];assert len(ech(M))==expected
  aug=([v+[N(S[i]==k)for k in range(1,7)]for v,i in zip(M,I)]if grade==6 else
       [v+[moments(k,S[i]-1)for k in range(1,5)]for v,i in zip(M,I)])
  assert len(ech(aug))==expected
 inds=[j for j in eq if C[j[0]]=='u6' or (j[1]==0 and C[j[0]]=='uf7')]
 M=[eq[j]for j in inds];assert len(ech(M))==11;w=sparse(M)
 for (i,dx),t in zip(d,w):A[i]=[a+t*b for a,b in zip(A[i],dx)]
 out=rows(A,qs,8);f=[]
 for k in range(3):
  good=[i for i,v in enumerate(out)if not v[k]];bad=[i for i,v in enumerate(out)if v[k]]
  assert all(S[i]==8 for i in bad)
  must=[i for i in C if C[i]in ['flat','u6']or(k<2 and C[i]=='l6')or(k==0 and C[i]=='uf7')]
  assert set(must)<=set(good);f.append((len(must),len(good),len(bad),bad[0]))
 # The full earlier correction space preserving the seven-core model and this leakage has rank 11 vs 12 on all three leaf-plus-six demands, for either root. No quadratic constraints are used in this exclusion.
 M=[v for (i,k),v in eq.items()if C[i]in ['u6','l6']]
 assert (len(ech([v[:-1]for v in M])),len(ech(M)))==(11,12)
 M=[v for (i,k),v in eq.items()if C[i]in ['u6','uf7','l6']]
 assert (len(ech([v[:-1]for v in M])),len(ech(M)))==(14,15)
 print('root sign',s,'paid (guaranteed,actual,failures,first failing index)',f,'all-three u6+l6 rank 11/12, all linear shapes 14/15')
 b=[[qs[k][0]]+[N(0)]*6+qs[k][1:]for k in (1,2,3)]
 if s==1:
  text=json.dumps({'A':[[key(v)for v in row]for row in A],'b':[[key(v)for v in row]for row in b],'lambda':[key(v)for v in L]},separators=(',',':'))+'\n'
  path=Path(__file__).with_name('literal.json')
  if write:path.write_text(text)
  else:assert path.read_text()==text
if __name__=='__main__':
 assert isqrt(D)**2!=D and isqrt(11*D)**2!=11*D
 for sign in [-1,1]:check(sign,'--write' in sys.argv)
