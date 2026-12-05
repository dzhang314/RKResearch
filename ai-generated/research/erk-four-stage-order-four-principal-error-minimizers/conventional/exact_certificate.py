#!/usr/bin/env python3
"""Exact algebra certificates for real 4-stage order-4 explicit RK residual norm minima.
Conventional principal coefficient residual e_t=(w_t−1/t!)/sigma(t), order-five trees.
All algebraic identities, Bernstein signs, root counts and isolation intervals use Q.
Floating root approximations are presentation only, never the feasibility/uniqueness proof.
"""
from pathlib import Path
import json,math
import sympy as s
R=s.Rational
x,y,d,a,r,u,v=s.symbols('x y d a r u v')
D=3-4*x-4*y+6*x*y
k=y*(y-x)/(2*(1-2*x));l=(1-x)*(3-4*y)/(2*D)
b2=(2*y-1)/(12*x*(y-x)*(1-x));b3=(1-2*x)/(12*y*(y-x)*(1-y));b4=D/(12*(1-x)*(1-y));b1=1-b2-b3-b4
A=s.zeros(4);A[1,0]=x;A[2,1]=k/x;A[2,0]=y-A[2,1];A[3,2]=b3*(1-y)/b4;A[3,1]=(l-A[3,2]*y)/x;A[3,0]=1-A[3,1]-A[3,2]
b=s.Matrix([b1,b2,b3,b4]);one=s.ones(4,1);c=s.Matrix([0,x,y,1]);C=s.diag(*c)
def power(v,z):return v.applyfunc(lambda u:u**z)
def wt(v):return (b.T*v)[0]
def ident(z):assert s.cancel(z)==0,z
for z in b.T*(s.eye(4)-C)-b.T*A:ident(z)
for u0,v0 in zip(A*one,c):ident(u0-v0)
oc=[(one,1),(c,R(1,2)),(power(c,2),R(1,3)),(A*c,R(1,6)),(power(c,3),R(1,4)),(C*A*c,R(1,8)),(A*power(c,2),R(1,12)),(A*A*c,R(1,24))]
for z,t0 in oc:ident(wt(z)-t0)
N=3-5*x-5*y+10*x*y
S=s.factor(120*wt(power(A*c,2))-6)
# Nine order-five trees, identified by standard elementary weight expression.
# Include exact weight, symmetry and expected scaled residual 240 e_t.
checks={
 'bAc3':(A*power(c,3),R(1,20),6,-2*N/3),
 'bA_cAc':(A*C*A*c,R(1,40),1,2*(5*y-3)),
 'bA2c2':(A*A*power(c,2),R(1,60),2,5*x-2),
 'bA3c':(A**3*c,R(1,120),1,-2),
 'bc4':(power(c,4),R(1,5),24,N/6),
 'bC2Ac':(C*C*A*c,R(1,10),2,3-5*y),
 'b_Ac2':(power(A*c,2),R(1,20),2,S),
 'bCAc2':(C*A*power(c,2),R(1,15),2,2-5*x),
 'bCA2c':(C*A*A*c,R(1,30),1,2)}
for label,(z,t0,sym,expected) in checks.items():ident(240*(wt(z)-t0)/sym-expected)
print('order conditions and residual identities pass',flush=True)
Sxy=-(14*x*x*y-6*x*x-30*x*y*y+42*x*y-15*x+20*y*y-27*y+9)/(2*(2*x-1)*D)
ident(S-Sxy)
H=1+d-a*(1+3*d);T=(5+15*d)*a*a+(7*d*d-26*d+5)*a+d*d+d;SS=T/(4*d*H)
ident(S.subs({x:(1-d)/2,y:(1+a)/2})-SS)
ident(s.diff(S,x)-5*(2*y-1)/(2*(1-y))*(y/(1-2*x)**2-(3-4*y)**2/D**2))
Sa=5*(2*(1-d)**2*(1+d)-H*H)/(4*d*H*H)
Sd=5*a*((a*(1+3*d))**2+4*a*d*(1-5*d)+7*d*d-2*d-1)/(4*d*d*H*H)
ident(s.diff(SS,a)-Sa);ident(s.diff(SS,d)-Sd)
# Exact rational inequalities used in the monotonic lex and L1 reductions.
assert R(115,18)-R(3136,961)>0
assert R(637,500)-R(203,200)**2>0
assert (R(41,75))**2+R(41,600)-1<0
leftbound=5/(4*R(1,5))*(2*(1-R(1,5))**2*(1+R(1,5))/(R(22,25)**2)-1)
assert leftbound<R(15,2)
assert 2*(1-R(9,25))**2*(1+R(9,25))-(R(4,5)+R(2,5)*R(9,25))**2>0
Delta=(7*d*d-26*d+5)**2-4*(5+15*d)*(d*d+d)
ident(Delta-(49*d**4-424*d**3+666*d*d-280*d+25))
assert Delta.subs(d,R(1,5))<0 and Delta.subs(d,R(9,25))<0
assert 1332-2544*R(9,25)>0
# Lex minimax after the fixed two errors.
xr=(2-r)/5;yr=(2-r)/(2*(1+2*r));Y=(17*r-4)/(1+2*r)
Q5=176*r**5+508*r**4-1109*r**3-568*r**2+619*r-104
f0=s.factor(S.subs({x:xr,y:yr})-r)
ident(f0+Q5/(4*(2*r+1)**2*(11*r*r+16*r-1)))
assert f0.subs(r,R(249,1000))>0 and f0.subs(r,R(1,4))<0
assert S.subs({x:R(7,20),y:R(7,12)})==R(263,1062)
# L1 exact univariate optimum after proving a=1/5.
G=(55*d-7)/12+3*(d-1)*(2*d-1)/(4*d*(d+2))
ident(SS.subs(a,R(1,5))-3*(d-1)*(2*d-1)/(4*d*(d+2)))
assert G.subs(d,R(1,4))==R(17,16)
Q4=55*d**4+220*d**3+283*d*d-18*d-18
ident(s.diff(G,d)-Q4/(12*d*d*(d+2)**2))
ident(s.diff(G,d,2)+3*(7*d**3-3*d*d-6*d-4)/(2*d**3*(d+2)**3))
assert Q4.subs(d,R(1,5))<0 and Q4.subs(d,R(9,25))>0
print('lex and L1 exact identities pass',flush=True)
# L2 exact strict convexity on the box B, independent of root approximations.
F=(1-5*d)**2/2+R(5,4)*(5*a-1)**2+R(17,144)*(1-5*d*a)**2+SS*SS
F0=s.factor(F.subs({d:R(2,7),a:R(11,60)}));assert F0==R(168656218601,640563323904)<R(17,64)
assert R(17,32)<R(3,4)**2 and R(17,80)<R(1,2)**2
fd,fa=[s.factor(s.diff(F,z)) for z in (d,a)]
ident(fd-(5*(5*d-1)-R(85,72)*a*(1-5*d*a)+2*SS*Sd))
ident(fa-(R(25,2)*(5*a-1)-R(85,72)*d*(1-5*d*a)+2*SS*Sa))
M=[[s.factor(s.diff(F,z,w))for w in (d,a)]for z in (d,a)]
U=s.cancel(72*d**4*H**4*M[0][0]);V=s.cancel(5184*d**6*H**7*s.factor(M[0][0]*M[1][1]-M[0][1]**2))
assert s.fraction(U)[1]==1 and s.fraction(V)[1]==1
def bern2(P,box):
 d0,d1,a0,a1=box
 p=s.Poly(P.subs({d:d0+(d1-d0)*u,a:a0+(a1-a0)*v}),u,v)
 n,m=p.degree(u),p.degree(v);B=[]
 for i in range(n+1):
  for j in range(m+1):
   B.append(sum(p.coeff_monomial(u**k*v**l)*s.binomial(i,k)*s.binomial(j,l)/(s.binomial(n,k)*s.binomial(m,l)) for k in range(i+1) for l in range(j+1)))
 return (n,m),B
box=[R(1,5),R(7,20),R(1,10),R(3,10)]
degU,bU=bern2(U,box);degV,bV=bern2(V,box)
assert degU==(8,6) and degV==(15,9)
assert min(bU)==R(2450308448,244140625)>0
assert min(bV)==R(204147816165844992,95367431640625)>0
print('L2 Bernstein signs pass',flush=True)
# Exact resultant and Sturm isolation (independent uniqueness check).
P=s.fraction(fd)[0];Q=s.fraction(fa)[0]
res=s.factor(s.resultant(P,Q,a));fac=s.factor_list(res)[1];Q28=[v for v,m in fac if s.degree(v,d)==28][0]
assert len([z for z,m in fac if s.degree(z,d)==28])==1
other=s.cancel(res/Q28);expected=(d+1)**5*d**6*(3*d+1)**6*(d-1)**12
assert s.Poly(s.cancel(other/expected),d).degree()==0
def variation(poly,z,L):
 seq=s.sturm(poly,z);signs=[s.sign(p.subs(z,L)) for p in seq];sg=[v for v in signs if v]
 return sum(int(i!=j) for i,j in zip(sg,sg[1:]))
assert variation(Q28,d,R(1,5))==14 and variation(Q28,d,R(7,20))==13
# Numerical values and independent exact rational enclosures.
rx=next(z for z in s.nroots(Q5,n=65,maxsteps=300)if z.is_real and R(249,1000)<z<R(1,4))
d1=next(z for z in s.nroots(Q4,n=65,maxsteps=300)if z.is_real and R(1,5)<z<R(9,25))
d2,a2=s.nsolve([fd,fa],(d,a),(.2845,.183),prec=85,tol=R(1,10**75),maxsteps=200)
def boxdecimal(z,k=30):
 n=int(s.floor(z*10**k));return R(n,10**k),R(n+1,10**k)
def isolate(poly,z,val,k=30):
 lo,hi=boxdecimal(val,k)
 assert poly.subs(z,lo)*poly.subs(z,hi)<0
 return [str(lo),str(hi)]
rbox=isolate(Q5,r,rx);d1box=isolate(Q4,d,d1);d2box=isolate(Q28,d,d2)
dl,dh=map(R,d2box);al,ah=boxdecimal(a2,27)
# Sign of F_a for all possible d in the isolating interval.
def bern1(p,lo,hi):
 pp=s.Poly(p.subs(d,lo+(hi-lo)*u),u);n=pp.degree()
 return [sum(pp.nth(k)*s.binomial(i,k)/s.binomial(n,k) for k in range(i+1)) for i in range(n+1)]
# Q/denom = fa; the denominator factor (3ad+a-d-1)^3 is negative on B.
assert min(bern1(Q.subs(a,al),dl,dh))>0
assert max(bern1(Q.subs(a,ah),dl,dh))<0
a2box=list(map(str,(al,ah)))
def numeric(z,n=30):return str(s.N(z,n))
def table_info(x0,y0):
 z={x:x0,y:y0}
 w={label:s.N(tup[3].subs(z) if hasattr(tup[3],'subs') else tup[3],45)for label,tup in checks.items()}
 norm1=sum(map(abs,w.values()))/240;norm2=s.sqrt(sum(v*v for v in w.values()))/240
 return {'c':list(map(numeric,[0,x0,y0,1])),
         'A':[[numeric(A[i,j].subs(z))for j in range(4)]for i in range(4)],
         'b':[numeric(v.subs(z))for v in b],
         'scaledErrors':{key:numeric(v)for key,v in w.items()},
         'sortedAbsScaled':[numeric(v)for v in sorted(map(abs,w.values()),reverse=True)],
         'L1':numeric(norm1),'L2':numeric(norm2)}
lex=table_info(xr.subs(r,rx),yr.subs(r,rx));L1=table_info((1-d1)/2,R(3,5));L2=table_info((1-d2)/2,(1+a2)/2)
out={'convention':'order-five principal B-series coefficient residuals e=(w-1/t!)/sigma(t)',
     'ordinaryLinfMinimum':'1/120',
     'lex':{'scalarPolynomial':[int(v)for v in s.Poly(Q5,r).all_coeffs()],'isolatingBracket':rbox,'r':numeric(rx),'tableau':lex},
     'L1':{'dPolynomial':[int(v)for v in s.Poly(Q4,d).all_coeffs()],'isolatingBracket':d1box,'d':numeric(d1),'a':'1/5','tableau':L1},
     'L2':{'dPolynomial':[int(v)for v in s.Poly(Q28,d).all_coeffs()],
           'dBracket':d2box,'aBracket':a2box,'d':numeric(d2),'a':numeric(a2),'variableObjective':numeric(F.subs({d:d2,a:a2})),
           'sturmVariations':[14,13],'BernsteinMinimumNumerators':[str(min(bU)),str(min(bV))], 'BernsteinCount':[len(bU),len(bV)],'tableau':L2}}
Path(__file__).with_name('results.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
print('All 8 generic order conditions and 9 residual identities verified exactly.')
print('Hessian Bernstein certificates:',len(bU),str(min(bU)),len(bV),str(min(bV)))
print('L2 resultant Sturm: 14→13, exact d and a enclosures. All global minima unique as in proof.')
for name in ('lex','L1','L2'):print(name,out[name].get('r',out[name].get('d')),out[name]['tableau']['c'][1:3],out[name]['tableau']['L1'],out[name]['tableau']['L2'])
