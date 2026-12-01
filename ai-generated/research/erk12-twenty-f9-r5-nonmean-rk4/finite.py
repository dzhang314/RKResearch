"""Exact generic non-mean stage-order scalar elimination; no float and no scan of tableaux."""
import sympy as S
from itertools import permutations
from hashlib import sha256
import json
Q=S.Rational
l,t,v,Y=S.symbols("l t v Y")
G=lambda x:x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
H=lambda x:x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
R=lambda x:(66*x**4-132*x**3+84*x*x-18*x+1)/132
B=lambda x:x*(x-1)
def fact(f):return S.factor(S.cancel(f))
def I(f,x):return S.integrate(f,(Y,0,x))
def polys():
    J3=lambda x:I(B(Y)*(Y-l),x)
    J4=lambda x:I(B(Y)*(Y-l)*(Y-t),x)
    F=S.Poly(S.numer(fact((R(l)*J3(t)-R(t)*J3(l))/(t-l))),t)
    Q0=H(l)*G(t)-H(t)*G(l)
    Nv=(v-l)*G(v)*Q0+(t-l)*G(t)*(G(l)*H(v)-H(l)*G(v))
    Iv=(t-l)*R(l)*R(t)*J4(v)-R(v)*((t-v)*J4(l)*R(t)+(v-l)*J4(t)*R(l))
    A=S.Poly(S.numer(fact(Nv/((v-l)*(v-t)*(t-l)*G(t)))),v)
    D=S.Poly(S.numer(fact(Iv/((v-l)*(v-t)*(t-l)))),v)
    assert [p.degree()for p in (F,A,D)]==[3,4,3]
    res=S.factor_list(S.resultant(A.as_expr(),D.as_expr(),v),l,t)[1]
    print('v resultant factors',[(S.degree(p,l),S.degree(p,t),e)for p,e in res],flush=True)
    assert sorted((S.degree(p,l),S.degree(p,t),e)for p,e in res)==[(0,4,3),(4,0,3),(16,16,1)]
    V=next(p for p,e in res if S.degree(p,t)==16)
    assert all(p==V or S.rem(132*R(l),p,l)==0 or S.rem(132*R(t),p,t)==0
               for p,e in res)
    out=S.factor_list(S.resultant(F.as_expr(),V,t),l)[1]
    print('stripped t resultant factors',[(S.degree(p,l),e)for p,e in out],flush=True)
    print('small factors',[S.factor(p)for p,e in out if S.degree(p,l)<20],flush=True)
    assert sorted((S.degree(p,l),e)for p,e in out)==[(4,9),(76,1)]
    K=next(p for p,e in out if S.degree(p,l)==4)
    assert S.rem(132*R(l),K,l)==0
    P=next(S.Poly(p,l,domain=S.ZZ)for p,e in out if S.degree(p,l)==76)
    assert P.is_irreducible
    h=sha256(json.dumps(list(map(str,P.all_coeffs())),separators=(",",":")).encode()).hexdigest()
    assert h=="576793b36834d1763166bee09f95bf70510d2c32f7aca8f616d7701c08af04de"
    print('degree76 factor digest',h,flush=True)
    norm=I(Y*(1-Y)*H(Y)**2,1)
    return F,S.Poly(V,t),A,D,P,norm

def coefficients(poly,vs):
    # Flatten descending outer coefficients into exact small monomial circuits.
    return [[(power,int(c))for power,c in S.Poly(f,*vs,domain=S.ZZ).terms()]for f in poly.all_coeffs()]
def convert(flat,pt,p):
    return [sum(c*prod_mod([pow(v,n,p)for v,n in zip(pt,e,strict=True)],p)for e,c in row)%p for row in flat]
def prod_mod(A,p):
    t=1
    for a in A:t=t*a%p
    return t
def evalc(co,x,p):
    r=0
    for a in co:r=(r*x+a)%p
    return r

def places(dat):
    F,V,A,D,poly,norm=dat
    a,b,c,d=coefficients(F,[l]),coefficients(V,[l]),coefficients(A,[l,t]),coefficients(D,[l,t])
    pc=list(map(int,poly.all_coeffs()))
    for p in (137,):
        if not pc[0]%p:continue
        Fr=lambda z:int(z.p)%p*pow(int(z.q),-1,p)%p
        fun_g=list(map(Fr,S.Poly(G(Y),Y).all_coeffs()))
        fun_h=list(map(Fr,S.Poly(H(Y),Y).all_coeffs()))
        df=lambda x,y:x*pow(y%p,-1,p)%p
        g=lambda q:evalc(fun_g,q,p)
        h=lambda q:evalc(fun_h,q,p)
        gg=g(1)
        HH=Fr(norm); qstar=Fr(Q(4,3465))
        f1=lambda x:df(x*x*(x-1)**2,2)
        ratio=lambda x:df(1+2*(2*x-1)**2,3)
        pol=lambda co:S.Poly.from_list(co,Y,modulus=p)
        for x in (27,):
            if not g(x) or evalc(pc,x,p):continue
            T1=pol(convert(a,[x],p));T2=pol(convert(b,[x],p))
            if T1.degree()!=3 or T2.degree()!=16:continue
            gcd=T1.gcd(T2)
            if gcd.degree()!=1:continue
            assert gcd.LC()==1
            y=-int(gcd.all_coeffs()[1])%p
            if y in (0,1,x) or not g(y):continue
            Z1=pol(convert(c,[x,y],p));Z2=pol(convert(d,[x,y],p))
            if Z1.degree()!=4 or Z2.degree()!=3:continue
            zz=Z1.gcd(Z2)
            if zz.degree()!=1:continue
            assert zz.LC()==1
            z=-int(zz.all_coeffs()[1])%p
            if z in (0,1,x,y) or not g(z):continue
            den=(df(h(x),g(x))-df(h(y),g(y)))%p
            if not den:continue
            eps=df(y-x,den);tau=(x+eps*df(h(x),g(x)))%p
            Gp=pol(fun_g);Hp=pol(fun_h)
            N=pol([1,-tau])*Gp+eps*Hp
            if N.eval(x) or N.eval(y) or N.eval(z) or N.gcd(N.diff()).degree()!=0:continue
            if not N.eval(0) or not N.eval(1):continue
            F0=N.exquo(pol([1,-x])*pol([1,-y])*pol([1,-z]))
            rr=[r for r in range(p)if not F0.eval(r)]
            if len(rr)!=3 or any(r in (0,1,x,y,z) or not g(r)for r in rr):continue
            # Reflect to primal endpoints. N_x(0)=N_y(1), N_x(1)=N_y(0).
            q=-eps*HH%p; u0=df(-q,int(N.eval(1)));u1=df(q,int(N.eval(0)))
            if not u0 or not u1:continue
            vals=[]
            for w,s in permutations(rr,2):
                w,s=(1-w)%p,(1-s)%p  # penultimate and last primal x
                cut=(2*s-1)**2%p
                H0=df(-f1(s)*(ratio(s)-cut),g(s))
                H1=df(-f1(w)*(ratio(w)-cut),g(w))
                K=f1(pow(2,-1,p))*(pow(3,-1,p)-cut)%p
                d0=( (w-s)*(-qstar*K-gg*(u0+u1)*H0)
                      -(H1-H0)*gg*(u1-(u0+u1)*s) )%p
                vals.append(d0)
            if all(vals):
                print('Guarded place p,l,t,v; final three roots; six late gates:',
                      p,x,y,z,rr,vals,flush=True)
                return p,x,y,z,rr,vals
    raise AssertionError("no guarded finite place found")

if __name__=="__main__":
    assert places(polys())==(137,27,5,107,[96,118,122],[10,32,135,8,122,44])
