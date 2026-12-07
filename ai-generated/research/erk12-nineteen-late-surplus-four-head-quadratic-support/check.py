"""Quadratic product exclusion using the four paid nonhost labels."""
from pathlib import Path
import hashlib, os, runpy
import sympy as s
p,t,u,X,a,b=s.symbols('p t u X a b')
D=2*p-4*u
R=(4*t-2*p)/(t*D)
Q=s.factor(p*u/(2*D)+X*((t-p)/4-p*u/(2*D))/t)
assert s.cancel(Q.subs(X,t)-(t-p)/4)==0
assert s.cancel(Q.subs(X,u)+R*u*(u-p)/4)==0
assert s.cancel(Q.subs(X,p)+p*(p-t)*(p-u)/(2*t*D))==0
assert s.cancel(Q.subs(X,0)-p*u/(2*D))==0
assert s.cancel(Q.subs({u:0,p:2*t})+X/4)==0
assert s.cancel(Q.subs(p,2*t).subs(X,u))==0
assert s.cancel(R.subs(p,2*t))==0
# Nonzero reflected weighted ratio implies b*d = gamma*h and
# hence d = P = gamma X/(beta/h), giving the genuine cubic.
gamma=s.symbols('gamma')
C=s.symbols('C0:3');P=sum(c*X**j for j,c in enumerate(C))
ratio=-4*Q/(X*(X-p));G=4*Q*P+gamma*X**2*(X-p)
assert s.cancel(G+X*(X-p)*(P*ratio-gamma*X))==0
assert s.degree(s.cancel(G).as_numer_denom()[0],X)==3
# At u=0 dividing only by a nonzero measured clock leaves a quadratic.
assert s.cancel(G.subs({u:0,p:2*t})/X-(-P+gamma*X*(X-2*t)))==0
print('Exact weighted affine identities, cubic relation and zero-unit quadratic reduction passed.')
# Pin the necessary original weighted proof and neutral census bytes,
# including its independent scalar arithmetic.
W=Path(__file__).resolve().parent
roots=[W.parent,*[Path(p) for p in os.environ.get('RK_M5_INPUT_ROOTS','').split(os.pathsep) if p],W.parents[3]/'rk-main/ai-generated/research']
old={
 'erk12-nineteen-aligned-fifth-localized-four-five/README.md':'3028b863f99ab7a164ade312e6980164c06cbeb2ccf20040ea770f12f60b4ef4',
 'erk12-nineteen-aligned-fifth-localized-four-five/replay.py':'38e0b1621b2b8791592a2e909d27f07188f42fed5836218a7720333704eca617',
 'erk12-nineteen-aligned-fifth-fibre-safe/README.md':'be70067cbcdfb1bb8c4cdea1cfd28b4901da77620453989de45fb9d0d07eedd5',
 'erk12-nineteen-full-spread-neutral-head-census/README.md':'52711f6b63e92b78f6449981c338fc8cc1681f156ea7627c6a063e4f3db3bcd9',
}
for rel,hash in old.items():
 f=next(root/rel for root in roots if (root/rel).is_file())
 assert hashlib.sha256(f.read_bytes()).hexdigest()==hash
 if rel.endswith('/replay.py'):runpy.run_path(str(f))
print('Four-head q=4: both quadratic products lie in K at either E7 rank; at E7=16 both vanish. Full r_f=5 noncore quadratic excluded.')
