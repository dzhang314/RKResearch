#!/usr/bin/env python3
"""Check the terminal-pair basis on the literal ERK7 and ERK12 tableaux."""
import sys
from fractions import Fraction as Q
import subprocess as sp,json,re,ast
repo=sys.argv[1] if len(sys.argv)>1 else '.';rev='b87469f307f8cbc24cf62bb2fce74f7e6ca613fe'
def blob(p): return sp.check_output(['git','-C',repo,'show',rev+':'+p],text=True)
def seven():
 s=blob('ai-generated/lean/RKCert/ReviewedNative/ERK7FactorialNine.lean')
 d=int(re.search(r'def D : Int := (\d+)',s)[1])
 a=ast.literal_eval(s.split('def rows : Array (Array Int) := ',1)[1].split('def nums',1)[0].strip().replace('#',''))
 b=ast.literal_eval(s.split('def nums : Array Int := #',1)[1].splitlines()[0])
 return [[Q(x,d)for x in r]for r in a],[Q(x,d)for x in b]
def twelve():
 d=json.loads(blob('ai-generated/research/erk12-twenty-four-forward-alias/tableau.json'))
 return [list(map(Q,r))for r in d['A']], list(map(Q,d['b']))
dot=lambda u,v:sum(a*b for a,b in zip(u,v,strict=True))
had=lambda u,v:[a*b for a,b in zip(u,v,strict=True)]
mat=lambda M,v:[dot(r,v)for r in M]
def insert(D,v):
 v=list(v)
 for i,w in sorted(D.items()):
  if v[i]: v=[a-v[i]*b for a,b in zip(v,w,strict=True)]
 j=next((i for i,a in enumerate(v)if a),None)
 if j is None:return None
 D[j]=[a/v[j]for a in v];return D[j]
def basis(vs):
 D={}
 for v in vs:insert(D,v)
 return list(D.values())
def purecheck(p,k,data):
 A,b=data; n=len(b); A=[r+[Q(0)]*(n-len(r))for r in A]; c=list(map(sum,A))
 h=3 if p==7 else 11
 assert p<=2*k+2
 G=[[],[]]
 for j in range(2,p):
  q=[j*a-b for a,b in zip(mat(A,[x**(j-1)for x in c]),[x**j for x in c],strict=True)]
  if j<=k:assert not any(q[h:])
  G.append(basis(G[-1]+[mat(A,v)for v in G[-1]]+[had(c,v)for v in G[-1]]+[q]+
         [had(u[:h],v[:h])+[Q(0)]*(n-h) for i in range(2,j-1) for u in G[i] for v in G[j-i]]))
  if j<=k:assert all(not any(v[h:])for v in G[-1])
 print('order',p,'rank joint flags',list(map(len,G)))
 assert all(not dot(b,v)for v in G[-1])
 assert all(dot(b,[x**j for x in c])==Q(1,j+1) for j in range(p))
 pairs=basis([[x**j for x in c]+[Q(1,j+1)] for j in range(p)]+[v+[Q(0)] for v in G[-1]])
 assert len(pairs)==n
 assert all(dot(b,u[:-1])==u[-1]for u in pairs)
 print('paid grouped checks:',p+len(G[-1]),'after joint moment reduction:',len(pairs))
purecheck(7,3,seven());purecheck(12,5,twelve())
