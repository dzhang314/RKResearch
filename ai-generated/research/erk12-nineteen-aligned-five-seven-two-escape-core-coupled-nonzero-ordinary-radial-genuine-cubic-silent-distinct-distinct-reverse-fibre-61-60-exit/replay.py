from pathlib import Path
from hashlib import sha256
from sympy import cancel, symbols

base=Path(__file__).resolve().parent.parent
past=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-prefix-match'/'replay.py'
assert sha256((past.parent/'SHA256SUMS').read_bytes()).hexdigest()=='06f4aa020f6f0ddc676a5d924d39ed893fe79905b8af43d3d3d0162d8aae7399'
assert sha256(past.read_bytes()).hexdigest()=='3229768ea72ade5d1e7f24861bda57ec5cf0f1cab0713f13845eb112c87957ea'
blocks=past.read_text().split('\nfor p,t,r,coeff in',1)
assert len(blocks)==2
exec(compile(blocks[0],str(past),'exec'))

p,t0=61,60
R0=fmpz_mod_poly_ctx(p)
F0=g['Fcurve'].to_dict()
fr=R0([sum(int(F0.get((i,j),0))*pow(t0,i,p)for i in range(127))for j in range(37)])
assert fr.degree()==36 and fr.gcd(fr.derivative()).degree()==0
fs=fr.factor()[1]
assert sorted((f.degree(),e)for f,e in fs)==[(1,1)]*3+[(2,1)]*2+[(7,1),(22,1)]
survivors=[]
for f,e in fs:
 K=Ext(Poly.from_dict({(i,):int(c)for i,c in enumerate(f.coeffs())},(symbols('r0'),),domain=GF(p)))
 r,t=K.generator,K(t0)
 tt,rr=[t**i for i in range(220)],[r**i for i in range(110)]
 def rv(poly):return sum((K(int(c))*tt[int(i)]*rr[int(j)]for (i,j),c in poly.to_dict().items()),K.zero)
 v0,v1=g['sqrs'][0][0],g['sqrs'][0][1]
 a,b,c,d=rv(v0.n),rv(v0.d),rv(v1.n),rv(v1.d)
 assert b!=K.zero and c!=K.zero and d!=K.zero
 A=Chart(K,t,r,-a*d/(b*c))
 cs=pair_coeff(A)
 assert A.U.degree()==4
 if all(polarized(*c,A.U,K)==K.zero for c in cs):
    assert f.degree()==1 and r==K(33)
    survivors.append(33)
assert survivors==[33]
print('degree-36 t=60 mod61 fibre: seven simple factors 1,1,1,2,2,7,22; only the linear r=33 component passes the unordered pair gate')

K,A,cs=old_replay(61,60,33)
x,R=A.x,A.R
H,I=A.H11,A.D11
P,theta=A.P,(x-1/A.t)*A.phi(x)
assert pgcd(P,(x-2)*theta).degree()==0
Z=theta*inverse(x-2,P)%P
W=H*inverse(Z,P)%P
C=[W,(x*W)%P,(x*x*W)%P]
rows=[[f.get((j,),K.zero)for f in C]for j in range(1,5)]
assert any(det([rows[i]for i in J],K.one)!=K.zero for J in combinations(range(4),3))

u,v,w=cs[0]
assert (u,v,w)==(K(2),K(16),K(0))
S=-u/v
a,b,c,d=(A.U.get((i,),K.zero)for i in (3,2,1,0))
dp1=S**3-2*S*x+a*(S*S-x)+b*S+c
dp0=x*x-S*S*x-a*S*x-b*x+d
assert S==K(38) and pgcd(dp1,dp0)==x-39
pair=x*x-S*x+39
assert A.U%pair==0 and pgcd(pair,pair.diff(x)).degree()==0
assert pgcd(pair,A.D11*(x-2)*A.old11).degree()==0
assert pgcd(profile_polynomials(A)[0],pair).degree()>=1
# No division by either residue p0 value is used.

Pi=A.old11*pair
A1=Pi*inverse(H,I)%I
C6=A.quo(Pi-H*A1,I)
y,idx,M,gcd0=minors_of_clock(P,Z,[C6,-H,-x*H],K)
assert len(idx)==3 and gcd0==y+1
assert any(det([M[j]for j in J],y.ring.one).degree()==3 for J in combinations(range(5),4))
xi=K(60)
vals=[[q(xi)for q in row]for row in M]
for J in combinations(range(5),3):
 sol=solve([vals[j][:-1]for j in J],[vals[j][-1]for j in J],K.one)
 if sol is not None:break
else:raise AssertionError('genuine match recovery rank')
assert all(dot(row[:-1],sol)==row[-1]for row in vals)
assert sol==[K(59),K(5),K(57)]
lam,k0,k1=sol
a8=(x-2)*(x-xi)*(lam*A1+I*(k0+k1*x))
c8=(x-2)*(x-xi)*(lam*C6-H*(k0+k1*x))
assert (c8-theta)%P==0
old=Pi*(x-2)**2
assert old.degree()==10 and pgcd(x-xi,old).degree()==0
F16=A.square(-c8,a8)
assert F16.degree()==16
F4=A.quo(F16.monic(),old*(x-xi)**2)
assert F4==x**4+10*x**3+24*x*x+56*x+16
assert pgcd(F4,F4.diff(x)).degree()==0 and pgcd(F4,old*(x-xi)).degree()==0
assert pgcd(F4,(1-A.t*x)*A.qq*P*a8*c8).degree()==0
assert 1-A.t*xi==K.zero and P(xi)==K.one
print('r=33: zero-affine rank gate fails; only unordered (sum,product)=(38,39) and normalized match -1, with a unit full-degree cubic match minor')
print('true tail quartic x^4+10x^3+24x^2+56x+16: old labels, reflected factors, and terminal q, head and marker denominators checked')

tau,u,rho,eta,S,Pm,qm=symbols('tau u rho eta S Pm qm')
N=3*rho**2-4*rho*(tau+u)+6*tau*u
D=tau*rho*(rho-2*u)
assert cancel(N.diff(u)*D-N*D.diff(u)-2*tau*rho**2*(rho-tau))==0
v=S+eta*Pm*N/(rho*D)
Psi=eta*rho*S*N*D+eta**2*Pm*N**2-rho**2*qm*D**2
assert cancel((v*v-S*v-qm*Pm)*rho**2*D**2-Pm*Psi)==0
assert cancel(Psi.subs(rho,0)-36*eta**2*Pm*tau**2*u**2)==0
print('cleared actual reverse square contradicts the surviving reflected-zero residue without dividing by the reduced ratio denominator')
print('complete conditional regular t=60 mod61 exclusion; other congruences and unrestricted real stage interval unchanged')
