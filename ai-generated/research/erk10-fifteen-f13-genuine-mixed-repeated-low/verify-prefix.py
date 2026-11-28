#!/usr/bin/env python3
"""Reconstruct actual strict lower K prefixes, independently of both C++ fits."""
from pathlib import Path
import json
from scalars import mat,I,p

def check(s):
 a,b=s['a'],s['b'];d,f=s['slopes']
 x=s['x']; y=s['y']; w=s['w'];u=s['u'];v=s['v']
 assert y==[(1-t)%p for t in x] and a and b and x[0]==1
 A=list(zip(w,[(q*t)%p for q,t in zip(y,w)],[(q*q*t)%p for q,t in zip(y,w)],
     [(q**3*t)%p for q,t in zip(y,w)],u,v))
 beta=(-2+4*b*I(3*a))%p
 ans=[]
 for n,(Y,W,U,V0) in enumerate(zip(y,w,u,v)):
  rhs=[Y*W,Y**2*W*I(2)+U,Y**3*W*I(3)+2*a*I(3)*U+beta*V0,
       Y**4*W*I(4)+a*a*U*I(2)+(b*b*I(a)-2*a+d*(Y-b))*V0,V0,f*(Y-b)*V0]
  M=[[A[j][k]for j in range(n)]+[rhs[k]%p]for k in range(6)]
  r,E=mat(M)
  row=[0]*n
  for s0 in E[:r]:
   q=next(i for i,k in enumerate(s0)if k)
   assert q<n
   row[q]=s0[-1]
  assert [sum(t*A[j][k]for j,t in enumerate(row))%p for k in range(6)]==[z%p for z in rhs]
  ans.append(row)
 s['actual_strict_reverse_K']=ans
 return s

if __name__=='__main__':
 rows=[check(json.loads(Path(f'm7-{z}-prefix.json').read_text()))for z in ('cofactor','hidden')]
 assert [len(q['x'])for q in rows]==[5,4]
 assert rows[1]['w'][0]==10
 print(json.dumps(rows,separators=(',',':')))
