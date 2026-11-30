"""Exact old rank and omitted-clock orientation for both Boole aliases."""
import json
from math import comb
from pathlib import Path
import sympy as S

x,y=S.symbols("X y")
sqrt=S.sqrt(305)
K=S.QQ.algebraic_field(sqrt)
q=S.Rational
rho=(165-3*sqrt)/340
n=K.from_sympy(rho)
HERE=Path(__file__).resolve().parent


def old_data():
    doc=json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    def ev(v):
        def poly(c):
            a=K.zero
            for z in c[::-1]:
                a=a*n+K.from_sympy(q(z))
            return a
        return poly(v[0])/poly(v[1])
    aa=[[ev(v)for v in row]for row in doc["A"]]
    dd=[[ev(v)for v in row]for row in doc["D"]]
    cc=[ev(v)for v in doc["c"]]
    dot=lambda a,b:sum((v*w for v,w in zip(a,b)),K.zero)
    h=[dot(row,[v**2 for v in cc])-v**3/3 for row,v in zip(aa,cc)]
    def apply(v):
        return S.Poly(sum(K.to_sympy(dot(row,v))*x**j for j,row in enumerate(dd)),x,domain=K)
    B=S.Poly(x*(x-1)*(x-rho),x,domain=K)
    v2,v3,v4=[apply([h0*t**j for h0,t in zip(h,cc)]).exquo(B)for j in (2,3,4)]
    v6=(S.Poly(x**6,x,domain=K)-apply([t**6 for t in cc])).exquo(B)
    l0=[q(5255,218)-q(7225,109)*rho,q(6345,872)-q(7225,436)*rho,
        q(1095,436)-q(765,218)*rho,1]
    assert K.convert(l0[0]*l0[2]-l0[1]**2)
    lf=lambda p:sum((K.from_sympy(c)*K.convert(l0[j])for (j,),c in p.terms()),K.zero)
    assert all(not lf(t) for t in (v2,v3,v6))
    assert lf(v4)
    assert any(K.from_sympy(v2.nth(i)*v3.nth(j)-v2.nth(j)*v3.nth(i))
               for i in range(3) for j in range(i+1,3))
    assert v6.degree()==3 and v6.LC()==1
    sigma=(B*B).diff().exquo(B)
    tau=(B*B*S.Poly(x,x,domain=K)).diff().exquo(B)
    assert not lf(sigma)
    assert lf(tau)==K.from_sympy(q(547,436)-q(480,109)*rho)
    assert lf(tau)
    return l0


def orient(l0,a=q(1,2)):
    ell=[sum(comb(i,j)*(-a)**j*l0[j]for j in range(i+1))for i in range(4)]
    nodes=[1,1-a,1-a*rho]
    D=lambda f:S.Poly(f,x,y,domain=K)
    B=D(S.prod(x-z for z in nodes))
    By=D(S.prod(y-z for z in nodes))
    phi=B*D(x-y)
    P6=S.Poly(S.jacobi(6,0,2,2*x-1),x).monic()
    assert all(sum(c/q(i+k+3)for (i,),c in P6.terms())==0 for k in range(6))
    P6=P6.as_expr()
    Ah=D(P6.subs(x,y))*B
    dp=S.diff(B.as_expr(),x)
    for z in nodes:
        Q=By.exquo(D(y-z))
        fac=(K.from_sympy(S.simplify(P6.subs(x,z)))/
             K.from_sympy(S.simplify(dp.subs(x,z)))**2)
        Ah+=(Q*Q*phi.exquo(D(x-z))).mul_ground(fac)
    raw=(By*By*D(P6)-(phi*Ah).diff(x)).exquo(B)
    new=sum((D(y**j).mul_ground(K.convert(ell[i])*K.from_sympy(c))
             for (i,j),c in raw.terms()),D(0))
    f=S.Poly(new.as_expr(),y,domain=K)
    return f,nodes,ell,P6


def sgn(value,embedding):
    t=K.to_sympy(K.convert(value))
    aa=t.xreplace({sqrt:S.Integer(0)})
    bb=(t-aa)/sqrt*embedding
    assert aa.is_Rational and bb.is_Rational
    if aa==0:
        return int(S.sign(bb))
    if bb==0 or (aa>0)==(bb>0):
        return int(S.sign(aa))
    return int(S.sign(aa) if aa*aa>305*bb*bb else S.sign(bb))


def switches(signs):
    signs=[u for u in signs if u]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


ROOTS={
  1:[(".483",".486"),(".622",".626"),(".894",".897"),(".943",".946")],
 -1:[(".478",".481"),(".715",".718")],
}


def main():
    ell=old_data()
    f,nodes,_,_=orient(ell)
    assert f.degree()==6 and S.gcd(f,f.diff()).degree()==0
    assert not any(not K.convert(f.eval(v))for v in [0,*nodes])
    st=f.sturm()
    print("Actual exceptional shallow rank three; first derivative inside, second derivative outside.")
    print("Exact omitted-clock orientation polynomial has degree six.")
    for emb in (1,-1):
        plus=switches([sgn(t.LC(),emb)for t in st])
        minus=switches([(-1)**t.degree()*sgn(t.LC(),emb)for t in st])
        assert minus-plus==len(ROOTS[emb])
        for lo,hi in ROOTS[emb]:
            a,b=map(q,(lo,hi))
            sa=switches([sgn(t.eval(a),emb)for t in st])
            sb=switches([sgn(t.eval(b),emb)for t in st])
            assert sa-sb==1
            assert all(sgn(a-z,emb)*sgn(b-z,emb)==1 for z in [0,*nodes])
        print("rho", "minus" if emb==1 else "plus",
              ":", len(ROOTS[emb]), "simple admissible real roots, exactly one in each bracket", ROOTS[emb])


if __name__=="__main__":
    main()
