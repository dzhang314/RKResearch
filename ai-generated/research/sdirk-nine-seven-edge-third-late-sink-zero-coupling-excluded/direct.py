"""Interpolate early mass restrictions from separately solved five-individual-row physical systems."""
from pathlib import Path
import importlib.util,json
from flint import nmod_poly as P
here=Path(__file__).resolve().parent;old=here.parent/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'
spec=importlib.util.spec_from_file_location('literal_world',old/'direct.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def raw(W,x,y,mode,tweak):
 o,e,I,c=W.o,W.e,W.I,W.c;H,U,w,D,Y,tail=W.h(x,y);read,tau=W.old(x,y,'25')
 def col(t,E):
  Z=read(t,E);return [v[1]/w if j==4 else v[1]for j,v in enumerate(Z)]
 if mode==0:
  # Recover four bi-affine coefficients at a shifted rectangle, not the original 0/1 grid.
  a,b=(W.k(-2),W.k(3))if tweak else (W.k(2),W.k(-3));Z=[col(t,m.fac([I,r],e))for r,t in ((a,b),(a+e,b),(a,b+e),(a+e,b+e))]
  rows=[]
  for A,B,C,D in zip(*Z):
   d=D-B-C+A;r=B-A-b*d;t=C-A-a*d;rows.append([A-a*r-b*t-a*b*d,r,t,d])
 else:rows=list(zip(*(col(tau,E)for E in ([e],[o,e],[o,o,e]))))
 return rows,m.ev(U,c)-w*m.ev(W.L[3],c)
def product(W,s):
 u,c,e,o=W.u,W.c,W.e,W.o;G=m.fac([u,2-u],e);l=m.ev(W.L[3],c);la=W.m(7,[e])
 def f(z):
  U=m.prod(G,[z,-s,e]);return la*m.ev(U,c)-l*W.m(4,U)
 a,b=W.k(-4),W.k(5);fa,fb=f(a),f(b);return (a*fb-b*fa)/(fb-fa)
def gates(Z,mode):
 if mode==0:return [m.determinant(Z)]+[m.segres(Z[:j]+Z[j+1:])for j in range(4)]
 return [m.determinant(Z[:j]+Z[j+1:])for j in range(4)]
def value(W,t,mode,anchor,x0,rev):
 c,p=W.c,W.p
 if anchor==0:
  x,y=W.k(x0),W.k(t);Z,g=raw(W,x,y,mode,rev);return gates([list(Z[0]),list(Z[1]),[a*m.ev(W.L[3],y)for a in Z[3]],[a*g for a in Z[4]]],mode)
 s=W.k(t);v=product(W,s);roots=P([int(v),int(-s),1],p).roots()
 if len(roots)!=2:raise ArithmeticError
 x,y=[W.k(int(r))for r,h in sorted(roots,key=lambda z:int(z[0]),reverse=rev)]
 Z,g=raw(W,x,y,mode,rev);assert not g;sl=[(b-a)/(y-x)for a,b in zip(Z[2],Z[3])];co=[a-x*b for a,b in zip(Z[2],sl)]
 return gates([list(Z[0]),list(Z[1]),co,sl],mode)
def unanchored(W,line):
 c,I,e,o,p=W.c,W.I,W.e,W.o,W.p;M=W.m;A=[M(2,[-I,e]if j==0 else [o]*j+[-I,e])for j in range(6)]
 Q=m.solve([A[i:i+3]for i in range(3)],[-v for v in A[3:]])+[e];roots=P([int(v)for v in Q],p).roots()
 assert sorted(int(r)for r,j in roots)==[r for r,Z in line]and all(j==1 for r,j in roots)
 for f,pair in line:
  f=W.k(f);H=[Q[1]+f*(Q[2]+f),Q[2]+f,e];assert m.prod([-f,e],H)==Q
  for mode,gold in enumerate(pair):
   E,S=(m.fac([I,f],e),H)if mode==0 else(H,m.fac([I,f],e))
   def defect(s):
    _,_,_,D,Y,_=W.h(s,o);return Y+S[1]*D
   b0,b1=W.k(-3),W.k(4);f0,f1=defect(b0),defect(b1);b=(f1-f0)/(b1-b0);s=b0-f0/b
   for k in range(p):
    x=W.k(k);y=s-x
    try:read,_=W.old(x,y,'25')
    except ArithmeticError:continue
    _,_,w,D,Y,_=W.h(x,y);Wc=read(S[0]*D,E)[4][1]/w;break
   assert [int(v)for v in (b,s,Wc,D)]==gold and all([b,Wc,D])
def run(p,q,u,x):
 receipt=json.loads((here/'controls.json').read_text())[str(p)];W=m.World(p,q,u,False);R=m.World(p,q,u,True);var=P([0,1],p);c=3*q
 for mode in (0,1):
  for guard in (0,1):
   xx=[];vv=[];n=25
   for t in range(p):
    try:z=value(W,t,mode,guard,x,False)
    except ArithmeticError:continue
    if len(xx)<2:assert z==value(R,t,mode,guard,x,True)
    xx.append(t);vv.append(list(map(int,z)))
    if len(xx)==n+1:break
   assert len(xx)==n+1;gs=[m.interpol(xx[:-1],list(y[:-1]),p)for y in zip(*vv)];assert [int(a(xx[-1]))for a in gs]==vv[-1]
   k=2*mode+guard;power=((3,4),(2,3))[mode][guard]
   if guard==0:H=var-c
   else:
    a=product(W,W.o);b=product(W,W.e)-a;H=P([int(a+c*c),int(b-c)],p)
   div=[divmod(f,H**power)for f in gs];assert all(not r for f,r in div);fs=[a for a,r in div];D=receipt[0][k]
   t=D['t'];gg=sum((a*pow(t,j,p)for j,a in enumerate(fs[1:])),P([],p));assert fs[0]==P(D['f'],p)and gg==P(D['g'],p)and fs[0].gcd(gg).is_one()
   print(p,['fourth','fifth'][mode],['second','singleton'][guard],len(xx),'mass calibrations; spare point and swapped orientation; independently recovered leading and Bezout pair')
 unanchored(W,receipt[1]);unanchored(R,receipt[1]);print(p,'unanchored: all three cubic roots, both late mates and opposite individual-row orders; same unnormalized units')
if __name__=='__main__':
 run(233,85,86,189);run(65537,3669,4081,46397)
