"""Exact checks for the four-outsider one-dirty-Gaussian reductions."""
from pathlib import Path
from sys import argv
from sympy import Poly, QQ, integrate, symbols

u,z,x=symbols("u z x")
Q=Poly(8*u**4-80*u**3+20*u*u+60*u+15,u,domain=QQ)
H=-2+u+4*u*u-u**3
U=H*(2*x-1-x*x/2)+(3*u-2)*(x-1)*(x-1-u)
M=integrate(U,x)-U
remainders=[]
for w in (2*u-z,2*u-1-2*z):
    r=Poly(M.subs(x,w),z).rem(Poly(z*z-2,z))
    c=Poly(r.nth(1),u,domain=QQ).rem(Q).primitive()[1].clear_denoms()[1]
    remainders.append(c.as_expr())
    assert Q.gcd(c).degree()==0
assert remainders==[-1036*u**3+664*u**2+493*u+143,-946*u**3+904*u**2+91*u+158]

# Import the exact unmodified shared prefix helpers, without choosing a CLI.
path=Path(argv[1])
b=path.read_text()
n=b.index('\nif "--three-distinct-outsiders-three-early-ap-regular-repeated-gauss-fourth" in argv[1:]:')
A={}
exec(compile(b[:n],str(path),"exec"),A)
A["place"](10079,(613,2326,5040,7754,9467))
p,ns,h,q,inv=(A[k] for k in ("p","nodes","half","q","inv"))
ts=(3830,7266,9065)
assert len(set(ts))==3
assert all(q(4*t**3-12*t*t+3*t+2)==0 and q(12*t*t-24*t+3) for t in ts)
counts=[0,0]
products=[1,1]
for ga in ns:
    if ga==h:
        continue
    C=(ga,h,q(1-ga))
    for t in ts:
        a=q(inv(ga)-1-t)
        assert q(ga*a) not in ns
        for j,fg in enumerate(((None,[a]),([a],None))):
            frames=A["fifth_rows"](C,True,*fg)
            assert len(frames)==j+1
            for _,_,values in frames:
                assert len(values)==(5 if j==0 else 1)
                for v in values:
                    counts[j]+=1
                    products[j]=q(products[j]*v)
assert counts==[60,24] and products==[9390,5935]
print("One dirty Gaussian: two exact clean-exterior cubics; dirty-exterior 60/24 fourth/fifth cuts, 9390/5935")
