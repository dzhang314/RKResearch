"""Independent FLINT factor-by-factor checks, with explicit redundant false hits."""
from flint import nmod_poly as P, fq_default_ctx as FC, fq_default_poly_ctx as PC, fmpz_mod_poly_ctx as MC
from itertools import permutations
from collections import Counter
D=[1,-27,225,-825,1485,-1287,429];H=[0,14,-336,2520,-8400,13860,-11088,3432]
rsall={1237:[184,435,507,731,803,1054],1361:[228,425,610,752,937,1134],202751:[8122,39185,86172,116580,163567,194630],202987:[9318,19286,22445,180543,183702,193670]}
def det(M):
 n=len(M)
 if n==1:return M[0][0]
 return sum((-1)**i*v*det([row[:i]+row[i+1:] for row in M[1:]]) for i,v in enumerate(M[0]))
def inp(p,rs,t,A):
 x=P([0,1],p);D0=P(D,p);Gr=x*D0;Gf=(x-1)*D0;Ga=x*Gf;H8=P(H,p)
 def prim(G,a,r,b=0):
  f,R=divmod(G,x-r);assert not R;j=f.integral();return (j(a)-j(b))/f(r)
 ro=[r for r in rs if r not in (t,A)]
 P0,_=divmod(D0,(x-t)*(x-A));Pbar=P0*pow(429,-1,p)
 h=x*(x-t)*(x-A)
 C=[prim(Gr,t,r)-H8(t)/H8(A)*prim(Gr,A,r) for r in ro]
 F=[(r-t)*prim(Gf,1,r,A)/(prim(Ga,1,r)*Pbar.derivative()(r)) for r in ro]
 l=[]
 for r in ro:
  e,_=divmod(Pbar,x-r)
  l.append((h*e*pow(int(e(r)*h(r)),-1,p)).integral())
 B=[[f(r)-H8(r)/H8(t)*f(t) for f in l] for r in ro]
 X=[[P([int(B[i][j])],p)-(ro[i]*x if i==j else 0) for j in range(4)] for i in range(4)]
 K=[[P([int(y)],p) for y in C]]
 for _ in range(3):K.append([sum(K[-1][i]*X[i][j] for i in range(4)) for j in range(4)])
 O=det(K)
 W=[(-1)**j*det([a[:j]+a[j+1:] for a in K[:3]]) for j in range(4)]
 return O,W,ro,P0,Pbar,F,x,Gr,prim


def one_late():
 for p,rs in rsall.items():
  counts=Counter(); bad=[]
  for t,A in permutations(rs,2):
   O,W,ro,P0,Pbar,F,x,Gr,prim=inp(p,rs,t,A)
   inv=[v.xgcd(O)[1]%O for v in W]
   S0=sum(u*v for u,v in zip(F,inv))%O
   S1=sum(u*v*r for u,v,r in zip(F,inv,ro))%O
   z=S1*S0.xgcd(O)[1]%O
   h=x*(x-t)*(x-A)
   docs=[]
   for r in ro:
    ell,er=divmod(Pbar,x-r)
    assert not er
    docs.append(ell*pow(int(h(r)*ell(r)),-1,p))
   for R,n in O.factor()[1]:
    assert n==1
    if R.degree()==1:
     C=FC(p,1); s=C(int(-R[0]/R[1]))
    else:
     C=FC(modulus=MC(p)(list(map(int,R.coeffs()))));s=C.gen()
    def evz(f,r):
     d=C(0)
     for v in f.coeffs()[::-1]:d=d*r+int(v)
     return d
    zz=evz(z,s)
    Py=PC(C);y=Py.gen()
    fp=lambda poly:Py(list(map(int,poly.coeffs())))
    a0=fp(P0); pb=fp(Pbar)
    U=sum(fp(f)*evz(w,s) for f,w in zip(docs,W))
    if not U(zz):
     # If pb is nonzero the zero leading divisor makes the candidate impossible.
     if pb(zz):counts['zero denominator implies contradiction']+=1;continue
     bad.append((t,A,'both pivot zero'));continue
    if not pb(zz):bad.append((t,A,'Pb zero'));continue
    if zz in (C(0),C(t),C(A)):bad.append((t,A,'special late'));continue
    Q=pb-pb(zz)/U(zz)*U
    C3,Rm=divmod(Q,y-zz);assert not Rm
    if C3.gcd(C3.derivative()).degree()>0 or any(not C3(v) for v in (C(0),C(t),C(A),zz)):
     bad.append((t,A,'repeated or colliding R3')); continue
    for v in (t,A):
     w=C(v)
     out=w**3*(2*y-w)*a0-y**3*(2*w-y)*a0(w)
     if out.gcd(C3).degree()>0:bad.append((t,A,'one'))
    if (C(t)-2*y).gcd(C3).degree()>0:bad.append((t,A,'half'))
    c0,c1,c2=[C3[i] for i in range(3)]
    X=(y,Py([]));Y=(Py([]),Py([1]));one=(Py([1]),Py([]));zero=(Py([]),Py([]))
    D0=y*y+c2*y+c1;D1=y+c2
    def plus(a,b):return ((a[0]+b[0])%C3,(a[1]+b[1])%C3)
    def times(a,b):
     e=a[1]*b[1]
     return ((a[0]*b[0]-e*D0)%C3,(a[0]*b[1]+a[1]*b[0]-e*D1)%C3)
    def scale(a,c):return (c*a[0],c*a[1])
    def ev(f,a):
     out=zero
     for v in f.coeffs()[::-1]:out=plus(times(out,a),scale(one,v))
     return out
    def term(a,b):return times(times(times(a,times(a,a)),plus(scale(b,2),scale(a,-1))),ev(a0,b))
    d,e=plus(term(X,Y),scale(term(Y,X),-1))
    norm=(d*(d-e*D1)+e*e*D0)%C3
    if norm.gcd(C3).degree()>0:bad.append((t,A,'both'))
    counts[('computation extension', R.degree())]+=1
  expect=[(731, 435, 'both')] if p==1237 else []
  assert bad==expect, (p,bad,expect)
  print(f"one_late {p}: all 30 ordered pairs; extension receipt {counts}; redundant hits {bad}.")

def two_late():
 for p,rs in rsall.items():
  out=Counter(); bad=[]
  for th,A in permutations(rs,2):
   O,W,ro,P0,Pbar,F,x,Gr,prim=inp(p,rs,th,A)
   fixedA=[int(prim(Gr,A,r)) for r in ro]
   h=x*(x-th)*(x-A)
   ell=[divmod(Pbar,x-r)[0] for r in ro]
   card=[e*pow(int(e(r)),-1,p) for e,r in zip(ell,ro)]
   Ub=[c*pow(int(h(r)),-1,p) for c,r in zip(card,ro)]
   for Opart,n in O.factor()[1]:
    assert n==1
    if Opart.degree()==1:
     C=FC(p,1); s=C(int(-Opart[0]/Opart[1]))
    else:
     C=FC(modulus=MC(p)(list(map(int,Opart.coeffs()))));s=C.gen()
    Py=PC(C); z=Py.gen()
    def evs(f):
     d=C(0)
     for v in f.coeffs()[::-1]:d=d*s+int(v)
     return d
    def fp(f):return Py(list(map(int,f.coeffs())))
    Wv=[evs(i) for i in W];assert all(Wv)
    U=sum(v*fp(q) for v,q in zip(Wv,Ub))
    tbase=[a*w for a,w in zip(fixedA,Wv)]
    cap=[]
    for r,t0 in zip(ro,tbase):
     q=Py([t0])
     for j in ro:
      if j!=r:q*=C(j)-z
     cap.append(q)
    RQ=sum(cap)
    if RQ.degree()!=3:out[('deg L',RQ.degree())]+=1
    if RQ.gcd(RQ.derivative()).degree()>0:out[('repeat L',RQ.gcd(RQ.derivative()).degree())]+=1
    # Interpolate candidate late hull coefficientwise.
    vals=[f*int(e(r)) for f,r,e in zip(cap,ro,ell)]
    raw=[sum(v*int(c[i]) for v,c in zip(vals,card)) for i in range(4)]
    assert raw[3]==RQ
    if raw[2].gcd(RQ).degree()>0:bad.append((th,A,'nonunit leading late poly'));continue
    inv=raw[2].xgcd(RQ)[1]%RQ
    l0=raw[0]*inv%RQ;l1=raw[1]*inv%RQ
    for v in (0,A,th):
     if (C(v*v)+C(v)*l1+l0).gcd(RQ).degree()>0:bad.append((th,A,f'special late {v}'))
    # Evaluate h*Pbar and h*U remainders over quotient without any root division.
    def rem(f):
     r0=Py([]);r1=Py([])
     for c in f.coeffs()[::-1]:
      r0,r1=(Py([c])-r1*l0)%RQ,(r0-r1*l1)%RQ
     return r0,r1
    p0,p1=rem(fp(h*Pbar)); u0,u1=rem(fp(h)*U)
    delt=(p0*u1-p1*u0)%RQ
    if delt.gcd(RQ).degree()>0:bad.append((th,A,'divisibility'))
    if RQ.degree()!=3:
     vr=[x*int(e(r)) for x,e,r in zip(tbase,ell,ro)]
     p=sum(v*fp(l) for v,l in zip(vr,card))
     if p.degree()!=2:out['infinity invalid deg']+=1
     else:
      p0=fp(h*Pbar)%p; u0=fp(h)*U%p
      if p0[0]*u0[1]-p0[1]*u0[0]==0:bad.append((th,A,'infinity'))
    out[('extension',Opart.degree())]+=1
  expect=[(731, 803, 'special late 0'), (731, 803, 'divisibility')] if p==1237 else []
  assert bad==expect, (p,bad,expect)
  print(f"two_late {p}: all 30 ordered pairs; extension receipt {out}; redundant hits {bad}.")

one_late()
two_late()
