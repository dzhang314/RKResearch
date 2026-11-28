#!/usr/bin/env python3
"""Exact outer-root discriminants and projective 2-adic exclusions."""
from importlib.util import spec_from_file_location,module_from_spec
from math import comb
from pathlib import Path
import argparse,sympy as S
ap=argparse.ArgumentParser()
ap.add_argument("moving_outer",type=Path)
ap.add_argument("--emit",type=Path)
arg=ap.parse_args()
sp=spec_from_file_location("moving_outer",arg.moving_outer/"replay.py")
O=module_from_spec(sp);sp.loader.exec_module(O)
c,f,r,t,v=S.symbols("c f R t v")
assert (c,f)==(O.c,O.f)
C=sum(p.as_expr()*r**j for j,p in enumerate(O.mn))
K=[S.Poly(C,f).nth(j) for j in range(3)]
K0=[S.Poly(u.subs(c,S.Rational(4,3)),r,domain=S.QQ)for u in K]
content,model=S.Poly(sum(q.as_expr()*f**j for j,q in enumerate(K0)),r,f,domain=S.QQ).primitive()
k=[S.Poly(model.as_expr().coeff(f,j),r,domain=S.ZZ) for j in range(3)]
assert k[2].LC()%7 and all(k[2].eval(z)%7 for z in range(7))
F=(k[1]**2-4*k[0]*k[2]).quo_ground(16)
fc=[int(F.nth(i))for i in range(7)]
assert fc==[279431049637,-4554406781024,28600367058824,-88602057413920,
            144244189321696,-118122355523040,38332379156400]
W=S.Poly(F.as_expr(),r,modulus=11)
assert W.degree()==6 and S.gcd(W,W.diff()).degree()==0
assert F.LC()%49 and F.LC()%7==0
ar=[int(F.nth(j))%8 for j in range(7)]
pr=[int(F.nth(6-j))*2**j for j in range(7)]
assert all(u%16==0 for u in pr)
assert ar==[5,0,0,0,0,0,0]
assert [x//16%8 for x in pr]==[3,4,0,0,0,0,4]
assert all(sum((x//16)*z**j for j,x in enumerate(pr))%8==3 for z in range(8))
print("c=4/3 affine genus-two model: K(f,R)=0 iff 4W=2 K2 f+K1, W²=P(R)")
print("K coefficient arrays (ascending in R)",[[int(x.nth(j))for j in range(4)]for x in k])
print("P ascending",fc)
print("K2 projectively rootless mod7; P squarefree mod11; infinity nonrational (v7 leading numerator 1)")
print("affine P mod8",ar,"and reciprocal P_h(1,2u)/16 mod8",[x//16%8 for x in pr])
# Important: preserve all odd content, even after extracting the square c².
D=S.Poly(K[1]**2-4*K[0]*K[2],c,r,domain=S.ZZ)
assert int(D.content())==3
Q=D.exquo(S.Poly(c**2,c,r,domain=S.ZZ))
assert (Q.degree(c),Q.degree(r))==(14,6)
tab=[[int(Q.coeff_monomial(c**i*r**j))for i in range(15)]for j in range(7)]
cases=((4,8,False,4,5),(4,8,True,8,3),(8,16,True,8,3),
       (16,32,False,6,7),(16,32,True,8,3),
       (0,32,False,6,3),(0,32,True,8,3))
def res(P,n):
    return S.Poly.from_dict({e:int(z)%n for e,z in P.terms() if int(z)%n},P.gens,domain=S.ZZ)
for a,d,rec,e,out in cases:
    if rec:
        expr=sum(int(k)*2**(6-j)*(a+d*t)**i*v**(6-j)for (i,j),k in Q.terms())
    else:
        expr=Q.as_expr().subs({c:a+d*t,r:v})
    P=S.Poly(expr,t,v,domain=S.ZZ)
    L=2**e
    assert all(int(x)%L==0 for x in P.coeffs())
    U=P.quo_ground(L)
    assert all(int(U.eval({t:a,v:b}))%8==out for a in range(8)for b in range(8))
    print("c =",a,"+",d,"t; reciprocal R" if rec else "t; affine R",
          "power",e,"polynomial mod 8",res(U,8).as_expr(),"all residues",out)
if arg.emit:
    lit=lambda l:"#["+",".join(lit(x) if isinstance(x,list) else str(x) for x in l)+"]"
    code=(Path(__file__).with_name("portable-template.txt")).read_text()
    code=code.replace("$K",lit([[int(p.nth(i))for i in range(4)]for p in k])).replace("$P",lit(fc)).replace("$Q",lit(tab))
    cert="\n".join(
        f"theorem uniform{n} : uniformCheck {a} {d} {'true' if rec else 'false'} {e} {out} = true := by decide +kernel\n"+
        f"#print axioms RKCert.ERK10OriginTwoAdic.uniform{n}"
        for n,(a,d,rec,e,out) in enumerate(cases))
    arg.emit.write_text(code.replace("$CASES",cert))
