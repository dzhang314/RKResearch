from pathlib import Path
from math import factorial,lcm,gcd
from functools import reduce
import io,contextlib
import flint,sympy as sp
base=Path(__file__).resolve().parent.parent
old=base/'erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant'/'replay.py'
ns={};exec(compile(old.read_text().split('A1=s.factor')[0],str(old),'exec'),ns)
z,r,x,Y=map(ns.get,('z','r','x','Y'));C,tau=ns['C'],ns['tau'];K,Er,E,D=map(ns.get,('K','Er','E','D'))
ps=-K(Y)*sp.diff(K(Y),Y)-5*C*Er(Y)
G,H=sp.fraction(sp.factor((D(x)*ps.subs(Y,x)+tau*ns['Bstar'].subs(Y,x))/(D(x)*E(x))))
poly=sp.Poly(ps+5*tau*ns['Br'],Y);ep=sp.Poly(E(Y),Y)
aa=[sp.Poly(sp.cancel(60*(H*poly.nth(i)-G*ep.nth(i))/(i+1)),z,r,x,domain=sp.ZZ) for i in range(1,6)]
A=sp.Poly(ns['a2'],z,r,x);assert [q.degree_list() for q in aa]==[(9,5,2)]*5 and A.degree_list()==(8,4,2)
print('all five literal normalized numerator coefficients have integer multidegree (9,5,2)')
cx=flint.fmpz_mpoly_ctx.get(('a2','a3','a4','a5','a6','T'),'lex');gens=cx.gens();a=gens[:5];T=gens[5]
M=sp.Matrix([[sp.Rational(factorial(i)*factorial(j),factorial(i+j+1)*s) for i in range(2,7)] for j,s in zip(range(2,6),[1,3,8,20])]);C0=lcm(*(int(q.q) for q in M))
assert M[:,:4].det()==sp.Rational(1,70976541081600000)
hs=[sum((int(M[j,i]*C0)*a[i]*T**i for i in range(5)),cx.constant(0)) for j in range(4)]
def norm(v):
    dc=v.to_dict();c=reduce(gcd,(abs(int(w)) for w in dc.values()))
    return cx.from_dict({m:int(w)//c for m,w in dc.items()})
h0,h1,h2,h3=hs;R=norm(norm(h0*h2-h1*h1).resultant(norm(h0*h3-h1*h2),'T'));S=norm(norm(h0).resultant(norm(h1),'T'))
P,left=divmod(R,S*a[0]**3*a[4]**3);assert not left;P=norm(P);d=P.to_dict();assert P.degrees()==(9,12,12,12,9,0) and len(d)==213 and {sum(m) for m in d}=={18} and max(abs(int(w)).bit_length() for w in d.values())==97
assert [(v.degrees(),c) for v,c in P.factor()[1]]==[(P.degrees(),1)] and norm(P*S*a[0]**3*a[4]**3) in (R,-R)
fix=list(M[:,:4].inv()*(sp.ones(4,1)-M[:,4]))+[1]
assert fix==[sp.Rational(9757441,33),sp.Rational(-25225204,11),sp.Rational(55440015,11),-3298682,1]
g0,g1=[sp.Poly(sum(M[j,i]*fix[i]*Y**i for i in range(5)),Y) for j in (0,1)];assert g0.gcd(g1).degree()==0
print('irreducible degree-18 form: 213 homogeneous monomials, maximum 97 bits; spurious common h2,h3 and endpoint loci removed by dense incidence proof')
p=1009;T=flint.nmod_poly([0,1],p);fq=lambda v:T[1]*int(v);ap=flint.nmod_poly([int(sp.Poly(A.as_expr().subs({z:6,r:187}),x).nth(i)) for i in range(3)],p)
assert ap.degree()==2 and sorted((int(q),n) for q,n in ap.roots())==[(230,1),(664,1)]
# Rebuild M from its original primitive factorization, not a modular interpolation.
from importlib.util import module_from_spec,spec_from_file_location
pp=base/'erk12-late-surplus-two-three-z3-row-rank'/'check.py';ss=spec_from_file_location('src',pp);mo=module_from_spec(ss);ss.loader.exec_module(mo)
m=mo.original_polynomials()['M'];mr=mo.specialize(m,1,[6,0,0,0],p);assert mr(187)==0 and mr.derivative()(187)!=0
for xx,want in [(230,[671,299,712,33,465]),(664,[789,758,411,76,361])]:
    sub={z:6,r:187,x:xx};v=[int(q.as_expr().subs(sub))%p for q in aa];df=60*int(H.subs(sub))%p;assert df and [w*pow(df,-1,p)%p for w in v]==want
    rows=[flint.nmod_poly([int(int(M[j,i].p)*pow(int(M[j,i].q),-1,p)*v[i])%p for i in range(5)],p) for j in range(4)]
    l0,l1,l2,l3=rows;f,g=l0*l2-l1**2,l0*l3-l1*l2
    assert f.degree()==g.degree()==8 and f.gcd(g).degree()==0
    ev=sum(int(w)*reduce(lambda j,pair:j*pow(pair[0],pair[1],p)%p,zip(v,m[:5]),1) for m,w in d.items())%p;assert ev
    print('normalized x',xx,'all scale roots excluded, full octic gcd one, primitive shape value nonzero')
assert 135*(2*90+36*4)+85*(2*162+36*8)==95760
print('nonzero normalized two-curve projection: bidegree at most (612,324); univariate z-degree at most 95760')
