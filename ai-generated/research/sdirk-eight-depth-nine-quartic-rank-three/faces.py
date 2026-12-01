"""Translated initial polynomials from exact bounded valuation wedges, no truncation inference."""
from sources import R,SourceFileLoader,Q,Z
from fractions import Fraction
ff=SourceFileLoader("mainQTranslatedFaces",str(R/"sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/faces.py")).load_module()
from flint import fmpq_poly as Q
from math import comb
def subfaceW(B,s,h,t):
 aa=ff.ords(B);off=ff.val(aa,s);de=s.denominator;xm=Q(h);xx=Q([0,1])%xm;pw=[Q([1])]
 for _ in range(144):pw.append(pw[-1]*xx%xm)
 bounds=8
 while True:
  W={}
  for(i,j),c in B.items():
   ed=(de*(i+j*s-off));assert ed.denominator==1;e=ed.numerator
   if e>bounds:continue
   for k in range(min(j,int((bounds-e)//t))+1):
    w=e+t*k
    if w not in W:W[w]={}
    z=W[w];z[k]=z.get(k,Q([]))+int(c)*comb(j,k)*pw[j-k]
  for w in sorted(W):
   z=W[w];nz=[k for k,row in z.items()if row]
   if nz:return w,[z.get(k,Q([]))for k in range(min(nz),max(nz)+1)]
  bounds*=2;assert bounds<1024
def prove(C,R):
 for inf in(False,True):
  A=ff.xd(C,inf);B=ff.xd(R,inf);a=ff.ords(A);b=ff.ords(B);tot=Fraction(a[max(a)][0]*max(b));nu=0
  for s in ff.slopes(a):
   f=Z(ff.face(a,s,0));g=Z(ff.face(b,s,0));n=f.degree()
   if not n:continue
   nu+=n;tot+=n*ff.val(b,s)
   for h,m in f.factor()[1]:
    if not(g%h).is_zero():continue
    aa=ff.ords(ff.shift(A,s,Q(h)));cnt=0;add=0
    for t in ff.slopes(aa):
     if t<=0:continue
     z=ff.face(aa,t,Q([]));k=len(z)-1
     if not k:continue
     w,F1=subfaceW(B,s,h,t);g0=ff.gcdk(z,F1,Q(h));cnt+=k;add+=w*k
     assert len(g0)==1
     print('  sub',inf,str(s),str(h),str(t),k,w,'gcd degree',len(g0)-1,flush=True)
    assert cnt==m;tot+=add*h.degree()/s.denominator
  assert nu==28 and tot==(-16188 if inf else 618)
  print('original order of first full outer at infinity'if inf else'original order of first full outer at zero',tot,'all 28 roots counted',flush=True)
