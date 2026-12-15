"""The fifteen-position W=row*P4 variant of the four-core first-read test."""
from pathlib import Path
from runpy import run_path
from sympy import Poly, QQ, groebner, isprime, symbols
data = run_path(str(Path(__file__).with_name('erk12-four-core-terminal-exclusion.py')))
r, z, L, B, h = (data[k] for k in ('r', 'z', 'L', 'B', 'h'))

# Recheck the small guards without the old five-proper-site equation A.
I = groebner([h.as_expr()] + [f.rem(h).as_expr() for f in (L,B)],
             z.as_expr(),r.as_expr(),domain=QQ)
assert I.reduce(z.as_expr())[1] == 0

def verify(p, r, z):
    inv = lambda x: pow(int(x),-1,p)
    def at(name):
        f = data[name]
        def ev(g):
            if not hasattr(g,'items'): return int(g)%p
            return sum(int(QQ.numer(t))*inv(QQ.denom(t))*pow(r,i,p)*pow(z,j,p)
                       for (i,j),t in g.items())%p
        return [ev(g) for g in f] if isinstance(f,list) else ev(f)
    T,G,H,D,S,P,k = map(at,('T','G','H','D','S','P','k'))
    assert D*k*r*(r-1)*z % p
    x = symbols('x')
    def poly(f): return Poly(sum(t*x**i for i,t in enumerate(f)),x,modulus=p)
    T,G,H = map(poly,(T,G,H))
    F = H.diff()
    def rem(f):
        a = f.eval(1)
        b = (f.eval(r)*inv(k)-a)*inv(r-1)
        return (f-F*Poly(a+b*(x-1),x,modulus=p)).rem(Poly(D*x*x-S*x+P,x,modulus=p))
    t = rem(T)
    i = 0 if t.nth(0) else 1
    assert t.nth(i)
    def fix(f):
        m = int(rem(f).nth(i))*inv(t.nth(i))%p
        return f-T*m
    g,h = map(fix,(G,H))
    X = poly([0,1])
    # Two additional gates for one extra anchored raw before the first living.
    def rank(columns):
        rows=[[int(f.nth(i))%p for f in columns] for i in range(8)]
        m=0
        for j in range(len(columns)):
            k=next((k for k in range(m,8) if rows[k][j]),None)
            if k is None: continue
            rows[m],rows[k]=rows[k],rows[m]
            rows[m]=[(u*inv(rows[m][j]))%p for u in rows[m]]
            for k in range(m+1,8):
                rows[k]=[(u-rows[k][j]*v)%p for u,v in zip(rows[k],rows[m])]
            m+=1
        return m
    nd=Poly(D*x*x-S*x+P,x,modulus=p)
    def four(f):
        a=f.rem(nd)
        return poly([f.eval(1),f.eval(r),a.nth(0),a.nth(1)])
    assert rank(list(map(four,(G,H,T))))==3
    assert rank([G,H,X*G.diff(),X*F])==4

    def J(f): return poly([0]+[int(f.nth(i))*inv(i+1) for i in range(7)])
    def M(f):
        return [sum(int(f.nth(i))*pow(z,7-i,p)*inv((i+j+1)*(i+j+2))
                    for i in range(8)) % p for j in range(4)]
    rows = list(map(list,zip(*map(M,(G,H,X*G,X*H,J(G),J(H))))))
    reads = [g,h,X*g,X*h,poly([]),poly([])]
    idx = []
    for j in range(6):
        k = len(idx)
        i = next((i for i in range(k,4) if rows[i][j]),None)
        if i is None: continue
        idx.append(j)
        rows[k],rows[i] = rows[i],rows[k]
        rows[k] = [u*inv(rows[k][j])%p for u in rows[k]]
        for i in range(4):
            if i!=k:
                rows[i] = [(u-rows[i][j]*v)%p for u,v in zip(rows[i],rows[k])]
    assert len(idx)==3
    tests = [(reads[j]-sum((reads[k]*rows[i][j] for i,k in enumerate(idx)),poly([]))).exquo(X)
             for j in range(6) if j not in idx]
    assert max(t.degree() for t in tests)==6
    assert tests[0].gcd(tests[1]).gcd(tests[2]).degree()==0

places = {(12,338148):(41,33), (12,1179576):(71,13), (27,18017057333952):(47,28)}
l,b,U = (data[k] for k in ('l','b','v'))
t = U.ring.gens[0]
assert U.degree()==174
for f,m in U.factor_list()[1]:
    if f.degree()<=2:
        assert not (t*(t-2)*(2*t-1)*(3*t*t-3*t-1)).rem(f)
        continue
    p,a = places.pop((f.degree(),int(f.LC)))
    assert isprime(p) and not f(a)%p and f.diff(t)(a)%p
    w = symbols('w')
    def red(g):
        return Poly(sum(int(c)*a**j*w**i for (i,j),c in g.items()),w,modulus=p)
    d = red(l)
    assert d.degree()==4 and d.nth(0)
    for q,_ in d.gcd(red(b)).factor_list()[1]:
        assert q.degree()==1
        verify(p,a,-int(q.nth(0))%p)
assert not places
print('PASS: all existing first-read tests and both extra-raw gates hold at the three places')
