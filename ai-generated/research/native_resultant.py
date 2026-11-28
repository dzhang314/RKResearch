#!/usr/bin/env python3
"""Exact modular Sylvester specialization/interpolation through FLINT's public nmod_poly routines."""
import ctypes as ct
from pathlib import Path
import flint
from time import monotonic
_LIB=None;_wired={}
def get_lib():
 global _LIB
 if _LIB is None:
  root=Path(flint.__file__).resolve().parent.parent
  cand=list((root/'python_flint.libs').glob('libflint*.so*'))
  assert len(cand)==1, cand
  _LIB=ct.CDLL(str(cand[0]))
 return _LIB
W=ct.c_ulong;L=ct.c_long;Ptr=ct.c_void_p;V=ct.POINTER(W)
def api(name,restype,*args):
 if name in _wired:return _wired[name]
 f=getattr(get_lib(),name);f.restype=restype;f.argtypes=list(args);_wired[name]=f
 return f
def as_arrays(D):
 da=max(i for i,j in D)
 db=max(j for i,j in D)
 arr=[[0]*(da+1) for j in range(db+1)]
 for (i,j),c in D.items():arr[j][i]=int(c)
 return arr
def in_mod(A,p):
 return [[int(c)%p for c in r] for r in A]
def native_eval_interpolate(AA,BB,p):
 aa,bb=in_mod(AA,p),in_mod(BB,p)
 m,n=len(aa)-1,len(bb)-1
 pA,pB=flint.nmod_poly(aa[-1],p),flint.nmod_poly(bb[-1],p)
 if pA.is_zero() or pB.is_zero():return None
 d=(len(aa[0])-1)*n+(len(bb[0])-1)*m
 N=d+1
 # At most deg(pA)+deg(pB) forbidden evaluation points; only use
 # specializations preserving both b degrees to match Sylvester values.
 assert N+pA.degree()+pB.degree()<p
 xs=[]
 for k in range(N+pA.degree()+pB.degree()):
  if pA(k)!=0 and pB(k)!=0:
   xs.append(k)
   if len(xs)==N:break
 assert len(xs)==N
 sx=(W*N)(*xs);sy=(W*N)()
 init=api('nmod_poly_init',None,Ptr,W)
 clear=api('nmod_poly_clear',None,Ptr)
 fit=api('nmod_poly_fit_length',None,Ptr,L)
 setc=api('nmod_poly_set_coeff_ui',None,Ptr,L,W)
 getc=api('nmod_poly_get_coeff_ui',W,Ptr,L)
 ev=api('nmod_poly_evaluate_nmod_vec_fast',None,V,Ptr,V,L)
 it=api('nmod_poly_interpolate_nmod_vec_fast',None,Ptr,V,V,L)
 res=api('nmod_poly_resultant',W,Ptr,Ptr)
 ln=api('nmod_poly_length',L,Ptr)
 # Larger than the public struct; use only public functions, without
 # relying on FLINT's internal coefficient-array field layout.
 work=[]
 def new(reserve=0):
   u=ct.create_string_buffer(256)
   init(u,p);work.append(u)
   if reserve:fit(u,reserve)
   return u
 try:
   a,b,out=new(m+1),new(n+1),new(N)
   def ev_all(ss):
      z=[]
      for coeff in ss:
        poly=new(len(coeff))
        for j,c in enumerate(coeff):setc(poly,j,c)
        rr=(W*N)()
        ev(rr,poly,sx,N)
        z.append(rr)
      return z
   AV,BV=ev_all(aa),ev_all(bb)
   for k in range(N):
       for j,v in enumerate(AV):setc(a,j,v[k])
       for j,v in enumerate(BV):setc(b,j,v[k])
       sy[k]=res(a,b)
   it(out,sx,sy,N)
   return [int(getc(out,j)) for j in range(ln(out))]
 finally:
   for z in work:clear(z)
def mpoly_result(A,B,p):
 C=flint.nmod_mpoly_ctx.get(('a','b'),modulus=p)
 a=C.from_dict({k:v%p for k,v in A.items()})
 b=C.from_dict({k:v%p for k,v in B.items()})
 z=a.resultant(b,'b')
 if z.is_zero():return []
 xs=z.to_dict()
 return [int(xs.get((i,0),0)) for i in range(z.degrees()[0]+1)]
