from itertools import combinations
import sympy as s
Z=s.symbols('Z');co=[]
for m,n in combinations(range(4),2):
    al=s.Rational(2**m-16,2**n-2**m);be=-1-al
    f=Z**4+al*Z**n+be*Z**m;c,rem=s.div(f,(Z-1)*(Z-2),Z)
    assert not rem
    p,q=s.Poly(c.subs(Z,Z+1),Z).all_coeffs()[1:];assert min(p,q)>0
    co.append((str(p),str(q)))
assert co==[('5','11'),('5','6'),('20/7','17/7'),('5','4'),('8/3','5/3'),('2','1')]
print('six quartic degrees: fixed reciprocal partner has scaled value zero; the other partner has real part less than one')
w,w0,wgt,Fp,Hp,T,nu,kap=s.symbols('w w0 omega Fp Hp T nu kap',nonzero=True)
B=wgt+T/(Fp*Hp);G=nu/Hp;Bw=w*T/(Fp*Hp);Gw=w*G
lhs=Bw-kap*Gw-w0*(B-kap*G)
target=T/Fp-w0*wgt*Hp/(w-w0)-nu*kap
assert s.cancel(lhs*Hp/(w-w0)-target)==0
print('shared weighted residue gives nu*kappa as a linear functional of T(xi) and H-prime(xi), with the fixed Lobatto correction')
u,v,k,a,b,L=s.symbols('u v k a b L');P=(Z-a)*(Z-b);C=P*(Z-k)
eq=(L+2)*P.subs(Z,v)-(1-u)*P.diff(Z).subs(Z,v)
gate=((L+2)*C.subs(Z,v)-(1-u)*C.diff(Z).subs(Z,v))*(v-k)+(1-u)*C.subs(Z,v)
assert s.expand(gate-eq*(v-k)**2)==0
assert s.cancel(s.diff((b-k)/(a-k),k)-(b-a)/(a-k)**2)==0
print('fixed-half cubic: reciprocal determines the omitted root rationally; two nonzero measured head pools fix a loose root')
