"""Exact fixed binary resultant via several radix-2 evaluation grids and leading-aware holdouts."""
from pathlib import Path
from ctypes import c_int,c_uint32,CDLL,POINTER
from math import prod
from flint import nmod_poly as NP
from time import monotonic
from functools import lru_cache
import tempfile,subprocess
import sys,pickle,gzip
w=Path(__file__).resolve().parent
@lru_cache(None)
def library():
 folder=tempfile.TemporaryDirectory();so=Path(folder.name)/'indexed.so';subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(w/'coset_sylvester.cc'),'-o',str(so)],check=True)
 return folder,CDLL(str(so))
def result(A,B,p=114689):
 fn=library()[1].rk_res_alias;ptr=POINTER(c_uint32);fn.argtypes=[c_uint32,c_int,c_int,c_int,ptr,c_int,c_int,ptr,ptr];fn.restype=c_int
 aa,bb=[z.to_dict() for z in (A,B)];(at,n),(bt,m)=[z.degrees() for z in (A,B)];bound=n*bt+m*at;N=2
 while N<=bound and (p-1)%(2*N)==0:N*=2
 blocks=1+bound//N;assert blocks*N<=p-1;alpha=next(a for a in range(2,p) if pow(a,(p-1)//2,p)!=1 and pow(a,(p-1)//7,p)!=1);roots=[];ys=[]
 for j in range(blocks):
  aj=pow(alpha,j,p);xs=[pow(aj,i,p) for i in range(max(at,bt)+1)]
  def pp(tab,m,n):return (c_uint32*((m+1)*(n+1)))(*[int(tab.get((i,k),0))*xs[i]%p for k in range(m+1) for i in range(n+1)])
  out=(c_uint32*N)();assert fn(p,N,n,at,pp(aa,n,at),m,bt,pp(bb,m,bt),out)==0;inv=pow(aj,-1,p);f=1;row=[]
  for a in out:row.append(int(a)*f%p);f=f*inv%p
  roots.append(pow(aj,N,p));ys.append(row)
 assert len(set(roots))==blocks;L=[];Z=NP([0,1],p)
 for i,a in enumerate(roots):
  q=NP([1],p)
  for j,b in enumerate(roots):
   if i!=j:q*=Z-b
  L.append(q*pow(int(q(a)),-1,p))
 out=NP([sum(int(L[j][i])*ys[j][l] for j in range(blocks))%p for i in range(blocks) for l in range(N)],p);assert out.degree()<=bound
 # Direct fixed-degree holdouts away from both the interpolation cosets and degree drops.
 for g in (0,1,1234,33717,81633):
  def atg(d,n):
   a=NP([sum(int(x)*pow(g,i,p) for (i,k),x in d.items() if k==j)%p for j in range(n+1)],p);return a
  f,h=atg(aa,n),atg(bb,m);fd,hd=f.degree(),h.degree()
  if fd==n and hd==m:assert int(out(g))==int(f.resultant(h))
 return out
