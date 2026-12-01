from pathlib import Path
import sys
from flint import fq_default_poly_ctx
from collections import Counter
from functools import reduce
from contextlib import redirect_stdout
from io import StringIO
from types import FunctionType
PUB=Path(__file__).resolve().parent.parent
PREFIX='sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-'
def src(n):return str(PUB/(PREFIX+n))
def star():
 sys.path.insert(0,src('star-cubic-closed'))
 import check_sixth_hole as q
 F,E,B,M,guard,a4,b4=q.model()
 for K,g,fac in q.components(M):
  W=fq_default_poly_ctx(K);X=W.gen()
  cv=lambda z:q.convert(z,g,K,W)
  bs=list(map(cv,B));assert all(j.degree()==6 for j in bs)
  common=reduce(lambda a,b:a.gcd(b),bs);assert common.degree()==1
  r=-common[0]/common[1];read=lambda z:cv(z)(r)
  d0,d1,d2,R,L=map(read,guard);assert all(z!=0 for z in (g,d2,R,L))
  e=-d1*g/d2;p=(d0+9*g**4*L/R)*g*g/d2
  a,b=read(E[0]),read(F[0]);assert a!=0 and b!=0
  H=W([read(z) for z in a4]+[K(0)])*a-W([read(z) for z in b4])*b
  assert H.degree()==4 and H(r)!=0
  Q=X**2-e*X+p
  yield 'cubic',K,W,g,r,H/H[4],X**2-4*g*X+2*g**2,Q
 sys.path.insert(0,src('star-regular-closed'))
 import check_regular_closed as p
 for K,W,g,r,q,H in p.fibers():
  X=W.gen()
  yield 'line',K,W,g,r,H,X**2-4*g*X+2*g**2,(X-q)*(X-(3*q-g)/2)
