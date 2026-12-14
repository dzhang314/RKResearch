#!/usr/bin/env python3
"""Exact audit of the rank-one ERK12 feed in the reusable block filtration."""
import json, posixpath, sys
from fractions import Fraction as Q
from hashlib import sha256
from subprocess import check_output
sys.dont_write_bytecode=True
repo=sys.argv[1] if len(sys.argv)>1 else ".";ref='17ccf1d7c0a15e6da80d46f790535a9410f5f338'
R='ai-generated/research';base=R+'/erk12-twenty-four-forward-alias'
read=lambda file:check_output(['git','-C',repo,'show',ref+':'+file])
class Blob:
 def __init__(self,p): self.path=p
 def __truediv__(self,name):return Blob(posixpath.normpath(posixpath.join(self.path,name)))
 def __str__(self):return self.path
 def read_bytes(self):return read(self.path)
 def read_text(self):return self.read_bytes().decode()
assert sha256(read(base+'/transport.json')).hexdigest()=='a3653613fa55c5c10395c64aa44efc8e21c6f7a15a3d2ea0f08ecd3028db7323'
source=read(base+'/regenerate.py')
assert sha256(source).hexdigest()=='ac26c522bc5cb9cae513e24b70875c7e1a68946a17ef6687f6647e2ce45762b1'
ns={'__name__':'audit_block12','VIRTUAL_HERE':Blob(base)}
mod=source.decode().replace('HERE=Path(__file__).resolve().parent','HERE=VIRTUAL_HERE')
exec(compile(mod,base+'/regenerate.py','exec'),ns)
capture={}
def profile(frame,event,arg):
 if event=='return' and frame.f_code is ns['rebuild'].__code__:
  capture.update(frame.f_locals)
sys.setprofile(profile)
try: literal=ns['rebuild'](Blob(R+'/erk-signed-reverse'))
finally:sys.setprofile(None)
arch=read(base+'/tableau.json')
assert sha256(arch).hexdigest()=='503b1b88467f56c01e905fb2067541208dd90f3e315606135b0c219f519da148'
assert (json.dumps(literal,indent=2)+'\n').encode()==arch
A0=capture['A'];A=capture['AC'];bc=list(reversed(capture['beta']));nf=11;nsf=31
q=Q(0)
padded=lambda A,n:[list(row)+[q]*(n-len(row)) for row in A]
A0,A=padded(A0,42),padded(A,42)
redirect = {i-1:j-1 for i,j in capture['mergers']}
reps = [i for i in range(42) if i not in redirect]
assert len(reps)==24
number = {i:j for j,i in enumerate(reps)}
owners = [number[redirect.get(i,i)] for i in range(42)]
def fold(v):
 out=[q]*24
 for i,a in zip(owners,v,strict=True):out[i]+=a
 return out
rows = padded([[Q(a) for a in r] for r in literal['A']],24)
assert all(fold(r)==rows[i] for r,i in zip(A,owners,strict=True))
assert fold([q]*nf+bc)==list(map(Q,literal['b']))
assert all(not any(r[i:]) for i,r in enumerate(A))
assert all(capture['rk'].paid_integer(a.denominator) for row in A for a in row)
assert all(capture['rk'].paid_integer(a.denominator) for a in bc)
F=[r[:nf] for r in A[:nf]]
B0=[r[:nf] for r in A0[nf:]];B=[r[:nf] for r in A[nf:]]
T=[r[nf:] for r in A[nf:]];L=padded(capture['L'],31);L=[r[::-1] for r in L[::-1]]
c=[sum(r) for r in F];x=[sum(r) for r in A[nf:]]
k=[capture['k'].get(capture['owner'].get(i,i),q) for i in range(nf,42)]
ell=capture['d']; dot=lambda u,v:sum(a*b for a,b in zip(u,v,strict=True))
def act(A,v):return [dot(r,v)for r in A]
def add(u,v):return [a+b for a,b in zip(u,v,strict=True)]
def sc(a,v):return [a*x for x in v]
def had(u,v):return [a*b for a,b in zip(u,v,strict=True)]
def powers(c,j):return [a**j for a in c]
def span(vs):
 D={}
 for v in vs:
  v=[Q(a) for a in v]
  for i,u in sorted(D.items()):
   if v[i]:v=add(v,sc(-v[i],u))
  i=next((i for i,a in enumerate(v) if a),None)
  if i is not None:D[i]=sc(1/v[i],v)
 return list(D.values())
assert B==[add(r,sc(a,ell)) for r,a in zip(B0,k,strict=True)]
assert all(bc[i]*T[i][j]==bc[j]*L[j][i] for i in range(31) for j in range(31))
assert x==[sum(r)for r in A0[nf:]]
assert all(dot(bc,powers(x,j))==Q(1,j+1)for j in range(12))
G={0:[],1:[]}
Sources=[];Base=[]
for j in range(11):
 if j>=2:
  prev=G[j-1]
  defect=add(sc(j,act(F,powers(c,j-1))),sc(-1,powers(c,j)))
  G[j]=span(prev+[act(F,v) for v in prev]+[had(c,v) for v in prev]+[defect]
            +[had(v,w)for i in range(2,j-1)for v in G[i]for w in G[j-i]])
 def sources(B):
  return span([act(B,v) for v in G[j]]+[add(sc(j+1,add(act(B,powers(c,j)),act(T,powers(x,j)))),sc(-1,powers(x,j+1)))])
 Sources.append(sources(B));Base.append(sources(B0))
 print('source index',j,'prefix rank',len(G[j]),'old/new source dimension',len(Base[-1]),len(Sources[-1]),flush=True)
assert not any(Sources[:5]) and not any(Base[:6])
assert len(Sources[5])==1 and not Base[5]
bkk=dot(bc,had(k,k));ell5=dot(ell,powers(c,5))
q6=add(sc(6,add(act(B,powers(c,5)),act(T,powers(x,5)))),sc(-1,powers(x,6)))
assert ell5==Q(-1,73728) and q6==sc(Q(-1,12288),k)
loss=dot(bc,had(q6,q6))
assert loss==bkk/Q(12288)**2
assert loss.numerator*pow(loss.denominator,-1,17)%17==15
print('First nonzero suffix primitive: -k/12288; its squared output is 15 mod 17.')
U=[[Q(1)]*31]
for d in range(6):
 for w in U:
  a=had(w,bc)
  assert all(not dot(a,v) for j in range(11-d) for v in Sources[j])
  assert all(not dot(a,v) for j in range(11-d) for v in Base[j])
  assert not dot(a,k)
 print('reverse degree',d,'rank',len(U))
 if d<5:U=span([act(L,v) for v in U]+[had(x,v) for v in U])
print('independent ERK12 rank-one modified-block filtration PASS')
