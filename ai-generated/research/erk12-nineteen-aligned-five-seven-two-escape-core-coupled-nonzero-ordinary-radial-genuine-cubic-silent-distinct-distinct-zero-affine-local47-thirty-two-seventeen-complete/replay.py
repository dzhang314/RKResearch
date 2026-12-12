from hashlib import sha256
from pathlib import Path
from itertools import combinations
from flint import fmpz_mod_poly_ctx
import sympy as s

base = Path(__file__).resolve().parent.parent
pins = [["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales","7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-four-twenty-five-disc","8679d76e67f9090e3e56ab42431edeefd96aaa2052a3bc821f0ddd4dc0a68c60"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite","ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-parameter-reduction","ee0298b286813072d38731af916a09d2b53228a3c216928aec01bba8f1a17638"]]
for packet, digest in pins:
    assert sha256((base / packet / 'SHA256SUMS').read_bytes()).hexdigest() == digest
sym = base / pins[2][0] / 'replay.py'
assert sha256(sym.read_bytes()).hexdigest() == '6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
arith = {}
exec(compile(sym.read_text().split('\nclass Chart:')[0], str(sym), 'exec'), arith)

# The two top coefficients of the genuine LB division determine its exact
# linear quotient. Work before any specialization or inversion of epsilon.
X, e, j, z, r, ep, a = s.symbols('X e j z r ep a')
Q = X**2-e*X+j
Q2 = Q.subs(X, 2)
xi = (e-2)/j
ga = 20-8*e+3*j
beta = ga/4-2*z
chi = 1-3*j*ep/2
E = 2*z-2*chi/3-3*e+3*j/2+s.Rational(14, 3)
ell = Q2/E
D2 = -r*(1-2*xi)*z-ga*(xi*r-1)/4
D = a*((z+r*beta*ep)*(X-2)+D2)
KV = (14-3*X**2-3*X)/12+s.cancel((X-1)*((3*X-7)*Q2+Q)/(X-2))/(3*Q2)
NB = s.Poly(s.cancel((4*ell*X**2*D/Q2-(2*X*(X-2)+12*ell*KV)*a*(X-r))*E/a), X)
assert NB.degree() == 3
assert s.cancel(NB.nth(3)-ep*(4*r*beta-2*j)) == 0
# T is monic of degree two with linear coefficient -(2+xi/ep).
LB_num = NB.nth(3)*X+NB.nth(2)+(2+xi/ep)*NB.nth(3)
assert s.cancel(LB_num-ep*((4*r*beta-2*j)*X+2*j*r)) == 0
Lc = (4*z*(X-2)+ga+2-e-4*chi*(X-1))/5
Mp = 4*(X-1)/5-ell*(X-2)
Ep = 4*ell*X**2/Q2+a*(X-r)*Mp
B10E = s.Poly(s.cancel(3*j*Ep*E+a*Lc*((4*r*beta-2*j)*X+2*j*r)), X)
assert B10E.degree() == 2
print('exact LB quotient: (a*epsilon/E)*((4*r*beta-2*j)*X+2*j*r); B10*E is integral')

K = arith['GF'](47)
R, x = arith['ring']('x', K)
t, rho = K(32), K(17)
D5 = lambda y: 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
A, B = D5(2*t), D5(t)
def quo(f, g):
    h, rest = divmod(f, g)
    assert rest == R.zero
    return h

def H0(x):
    return 2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x*x-528*t**5*x**3

f = x*x*(2-x)
assert 3*A*f(rho) != K.zero
kap = H0(rho)/(3*A*f(rho))
Fh = H0(x)-3*A*kap*f
aa = 4*Fh[3,]/A
q = quo(Fh, x-rho)/Fh[3,]
ee, jj = -q[1,], q[0,]
q2 = q(K(2))
assert (A, B, kap, aa, ee, jj, q2) == tuple(map(K, (17,32,26,39,29,27,20)))
xibar, gabar = (ee-2)/jj, 20-8*ee+3*jj
Dpoly = -3*x+(16*B-5*A)/A+12*kap*(x-1)
assert aa*rho*(1-2*xibar) != K.zero and xibar == K.one
zz = -(Dpoly(K(2))+aa*gabar*(xibar*rho-1)/4)/(aa*rho*(1-2*xibar))
bbeta = gabar/4-2*zz
den = 2*zz-K(2)/3-3*ee+3*jj/2+K(14)/3
assert zz == K(26) and bbeta == K(21) and den == K(33)
assert Dpoly[1,]-aa*zz == K.zero and aa*rho*bbeta == K(11)
lplus = q2/den
assert lplus == K(12)
print('epsilon reduces to zero with unit pre-division pi numerator 11; reciprocal roots 0 and 1')

vals = {e:int(ee),j:int(jj),z:int(zz),r:int(rho),a:int(aa),ep:0}
def red(c):
    h = s.cancel(c.subs(vals))
    return int(s.numer(h))*pow(int(s.denom(h)),-1,47)%47

b10 = [red(B10E.nth(i)) for i in range(3)]
assert b10 == [42,28,38]
mod = fmpz_mod_poly_ctx(47)
B10 = mod(b10).monic()
assert B10.degree() == 2 and all(B10(y) != 0 for y in range(47))
assert B10 == mod([11,23,1])
print('B10*E residues 42,28,38; monic irreducible quadratic Y^2+23Y+11')

P = -4*D5(t*x)/(3*A)
m = R(K(1)/3)+(A+4*B)*(x-2)/(3*A)+kap*(x-1)*(x-2)
J = (x-1)*q*aa*(x-rho)
assert quo(12*P+x**3*(3*x*x-15*x+20),x-2)-Dpoly*f == J
Lcv = R(K(31))+20*x
assert all(Lcv.get((i,),K.zero)==K(red(s.Poly(Lc,X).nth(i)))     for i in range(2))
Id = 3*jj*(1-x)+Dpoly*Lcv
Hd = f*Id+Lcv*J

U = s.Poly.from_dict({(i,):int(v) for i,v in enumerate(B10.coeffs())}, s.symbols('Y'), domain=K)
L = arith['Ext'](U)
Y = L.generator
ev = lambda h: sum(L(v)*Y**i for (i,),v in h.items())
assert ev(Id) == 16*Y-22 and ev(Id) != L.zero
V = ev(Hd)/ev(Id)
W = ev(P)-ev(m)*V
assert V == 16*Y+3 and W == 3*Y-3
print('actual tenth: scaled head denominator 16Y-22, V=16Y+3, W=3Y-3')

R0 = f-4*(x-1)*q/q2
R1 = quo((x-1)*(-3*x*(3*x-7)/2+q*(-3/q2+(K(15)/2+3*(4-ee)/q2)*(x-2)/q2)),3*(x-2))
R2 = (x-1)*(3*x-7+q/q2)/3
vp = K.one/zz-1
wp = P.get((5,),K.zero)-m.get((2,),K.zero)*vp
lead_row = (vp*R1.get((3,),K.zero)-3*wp/2, vp*R2.get((3,),K.zero)+wp)
lead_rhs = vp*vp-vp*R0.get((3,),K.zero)
assert (vp,wp,*lead_row,lead_rhs) == tuple(map(K,(37,14,43,6,41)))
print('scaled pole donor: V/X^3=37, W/X^5=14; square row (43,6) with RHS 41')
M = [list(map(L, lead_row)),[V*ev(R1)-3*Y*W/2,V*ev(R2)+(Y-2)*W]]
rhs = [L(lead_rhs),V*V-V*ev(R0)]
det = arith['det'](M,L.one)
assert det == L(-22) and det != L.zero
k,u = arith['solve'](M,rhs,L.one)
assert (k,u) == (22*Y+11,22-Y)
assert [arith['dot'](w,(k,u)) for w in M] == rhs
print('actual pole+tenth square determinant -22; k=22Y+11, u=22-Y')

a1 = -3*k/2-u
at_one = lambda g: L(g(K.one))
b1 = -(at_one(R0)+k*at_one(R1)+u*at_one(R2))+a1*at_one(m)
b0 = -a1*at_one(P)
w = 10*Y-10
assert b1 == -1-w and b0 == w and w != L.one
print('finite old clock reduces to 1; its integral head reduces to 1 or 10Y-10')

# Use only the exact harmonic calibrator from the symmetric formula. No
# affine polynomial model for the old pole and no substitute value of pi.
src = sym.read_text().split('\nfrom pathlib import Path',1)[0]
start = src.index('    l=D.get')
stop = src.index('    ht=f0(1);hi=f0(2)', start)
code = src[:start] + '''    assert pgcd(Q,x*(x-1)*(x-2)).degree()==0
    self.Q,self.D,self.N,self.P,self.m=Q,D,N,P,m
    self.Snorm=(x-1)*Q
    self.W0=(x-2)*a*(x-r)/12
    self.zeta=zeta
''' + src[stop:]
old = '        L=s.rem((AA+BB*VT)*s.inv2(K0+K1*VT,T),T)\n        assert L.degree()<=0\n        Arow.append(AA);Brow.append(BB);Erow.append(EE);Frow.append(FF);ell.append(L.get((0,),K.zero))'
new = '        Arow.append(AA);Brow.append(BB);Erow.append(EE);Frow.append(FF)'
assert code.count(old)==1
code = code.replace(old,new)
start=code.index('    b=s.rem(VT*VT')
stop=code.index('\n def quo',start)
code=code[:start]+'    return\n'+code[stop:]
old='    if isinstance(hp,list):'
assert code.count(old)==1
code=code.replace(old,old+'\n        hp=[self.quo(q-a,x-1) for q,a in zip(hp,out[0])]')
old='out.extend(self.coe2(self.rem(hp,self.Q)))'
assert code.count(old)==1
code=code.replace(old,'out.extend(self.coe2(self.rem(self.quo(hp-out[0],x-1),self.Q)))')
S={}
exec(compile(code,str(sym),'exec'),S)
A=S['Chart'](L,L(t),L(rho))
x=A.x
As=A.Snorm
hz=L(26)
assert A.Q==x*x+L(18)*x+27 and A.zeta==hz
D,N,P,m=A.D,A.N,A.P,A.m
lead=lambda f,n:f.get((n,),L.zero)
pole_d=hz*lead(A.quo(A.K0+A.K1*A.f(x),As),3)+lead(A.K1,3)
assert pole_d==L(15)
ellc=[]
aff=[]
for i in range(3):
 ai,bi=A.AA[i],A.BB[i]
 f0=A.quo(ai+bi*A.f(x),As)
 assert f0.degree()<=3 and bi.degree()<=3
 elli=(hz*lead(f0,3)+lead(bi,3))/pole_d
 ellc.append(elli)
 ai,bi=A.EE[i],A.FF[i]
 f1=A.quo(ai+bi*A.f(x),As)
 Wv=A.W(x,L.one)-A.W(x,L.zero)
 addon=A.R.zero if i!=2 else hz*A.W0-A.m-Wv
 assert f1.degree()<=2 and bi.degree()<=2 and addon.degree()<=2
 beta=(hz*lead(f1,2)+lead(bi,2)+lead(addon,2))*L(4)/5
 numerator1=bi(L.one)
 if i==2:
    numerator1 += -A.m(L.one)-Wv(L.one)
 value1=-numerator1*L(4)/5
 aff.append((value1-beta,beta))
assert ellc==list(map(L,(12,0,-17)))
assert aff==[tuple(map(L,w))for w in ((2,2),(16,-20),(18,-19))]
print('integral old calibration pivot 15; ell=(12,0,-17); true old moment coefficients',aff)

dj=A.db(Y,V)
cj=(Y-2)*(N(Y)-D(Y)*V)/12
assert cj==W-A.W(Y,V)
out=[]
for i,(ls,(a0,a1)) in enumerate(zip(ellc,aff)):
 ap=a0+x*a1
 h=A.quo(A.BB[i]-ls*A.K1+ls*(x-2)**2*D/12-ap*(x-2)*D/12,x-2)
 c=A.quo(A.AA[i]-ls*A.K0-ls*(x-2)**2*N/12+ap*(x-2)*N/12,x-2)
 er=A.EE[i](Y)+A.FF[i](Y)*V+(cj if i==2 else L.zero)-a0*dj-a1*(Y*dj+cj)
 assert h.degree()<=2 and c.degree()<=5
 assert h(Y)*V+c(Y)==L.zero
 out.append([h,A.R(er),c])
assert [o[1] for o in out]==list(map(A.R,(-18*Y-10,-7*Y-9,14*Y+5)))
assert all(a+(b+c)*L(3)/2==A.R.zero for a,b,c in zip(out[2],out[0],out[1]))
print('three actual retained-tenth coefficients', [o[1] for o in out])
old=(x-1)*A.Q*(1-x)*(x-Y)  # residue of (X-1)Q*epsilon*T*(X-X10)
RR=A.R0+k*A.R1+u*A.R2
qq=-3*k*x/2+u*(x-2)
a,b,c=out[0]
b0,b1,b2=out[1]
I=a*b1-b0*b
H=-c*b1+b2*b
tt=-a*b2+b0*c
assert I.degree()==2 and I[2,]==17-2*Y and I[2,]!=L.zero
assert H.degree()==5 and H[5,]==20*Y+18 and H[5,]!=L.zero
sq=H*H-H*I*RR-qq*I*(P*I-m*H)
assert sq.degree()==9
uu=A.quo(sq,old)
assert uu==x**4*(19*Y+22)-19*x**3-x*x*(3*Y+4)+x*(6*Y+6)+5-15*Y
assert uu.degree()==4 and S['pgcd'](I,uu)==A.R.one
print('primitive deflation gives full quartic',uu)
EU=S['Ext'](s.Poly.from_dict(uu.monic().to_dict(),s.symbols('X11'),domain=L))
x11=EU.generator
B=S['Chart'](EU,EU(t),EU(rho))
x=B.x
ps=lambda p:B.R.from_dict({(i,):EU(v) for (i,),v in p.items()})
I,H,tt=map(ps,(I,H,tt))
x10=EU(Y); v10=EU(V);w10=EU(W)
v11=H(x11)/I(x11);w11=B.P(x11)-B.m(x11)*v11
tap11=(x11-2)*tt(x11)/I(x11)
c10=EU(cj);c11=(x11-2)*(B.N(x11)-B.D(x11)*v11)/12
d10=EU(dj)
def psi(X):
 z=EU(t)*X
 return 132*z**7/7-330*z**6/6+300*z**5/5-120*z**4/4+20*z**3/3-z**2/2
def g7(X,V,W):
 return [X**i*V for i in range(5)]+[X**i*W for i in range(3)]+[psi(X)]
lead=lambda o,n:o.get((n,),EU.zero)
def pair(g, power=3):
 f=g(x,B.f(x),B.wh(x))
 a,b,c=g(x,EU.one,EU.zero),g(x,EU.zero,EU.one),g(x,EU.zero,EU.zero)
 vv=not isinstance(f,list)
 if vv:f,a,b,c=[f],[a],[b],[c]
 M=[]
 for f0,a0,b0,c0 in zip(f,a,b,c):
   dd=B.quo(f0-f0%B.Snorm,B.Snorm)
   av,aw=a0-c0,b0-c0
   zz=B.zeta
   pole=zz*lead(dd,power+1)+lead(av,power+1)+lead(aw*(zz*B.W0-B.m),power+1)
   finite=av(EU.one)+aw(EU.one)*(-B.m(EU.one))
   M.append((finite*(-EU(4)/5),pole*(EU(4)/5)))
 return M if not vv else M[0]
G=B.old_data_scalar(g7,physical=False)
assert all(len(v)==9 for v in G)
# k is integral here; actual second filled-pair feature is affine via virtual row.
G.extend(map(list,zip(*pair(g7))))
G.extend((g7(x10,v10,w10),g7(x11,v11,w11)))
norm=S['norm_ext']
ii=norm(I(x11))
nd=norm(S['det'](G,EU.one))
assert ii!=L.zero and nd==13-9*Y and nd!=L.zero
print('entire eleventh algebra: I norm and grade-seven feature norm',ii,nd)
lambdas=[]
for i,test in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
 co=B.fit0(test)
 residual=lambda x,v,w:test(x,v,w)-S['dot'](co,B.bb(x,v))
 a0,ep2=pair(residual,2)
 lambdas.append(ep2)
assert lambdas==list(map(EU,(2,-20,-19)))
print('true higher quadratic donor leaders',lambdas)

X=B.x
U=ps(uu.monic())
U3=B.quo(U,X-x11)
assert U3.degree()==3 and U3[3,]==EU.one
J=(x10-1)*d10+c10
Treal=(X-2)*tt
Simp=(X-1)*(X-2)*(B.N*I-B.D*H)/12-J*Treal
PZ=B.P*I-B.m*H
gv=[X**j*H for j in range(5)]+[X**j*PZ for j in range(3)]+[psi(X)*I]
for j,lc in enumerate(lambdas):
 rhs=[EU.zero]*7+[lc*(x10-1)*c10,lc*((x11-1)*c11-J*tap11)]
 fit=S['solve'](G,rhs,EU.one)
 assert fit is not None
 assert [S['dot'](v,fit) for v in G]==rhs
 actual=(lc*Simp-S['dot'](fit,gv))%U3
 xn=[[(actual*X**q%U3).get((i,),EU.zero)for q in range(3)]for i in range(3)]
 n=norm(S['det'](xn,EU.one))
 assert n==(7*Y+11,23-11*Y,-13*Y-7)[j] and n!=L.zero
 print('epsilon-scaled physical residual norm',j,n)
print('complete paid (32,17) exclusion in all residue extensions')
