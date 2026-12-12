#!/usr/bin/env python3
from itertools import combinations
import flint as F
import sympy as S

a,b,x,k,v,u,z,T=S.symbols("a b x k v u z T")
sol=S.solve([u+z+v*T,a*u+b*z+(x*v+k)*T],[u,z])
E=-(a*a*u+b*b*z+x*(x*v+2*k)*T)
assert S.cancel(E.subs(sol)-T*(-(x-a)*(x-b)*v+(a+b-2*x)*k))==0
print("raw-eleven second commutator tap formula verified")
Y,p=S.symbols("Y p")
phi=Y**2*(6*Y**2-15*p*Y+10*p*p)/120
assert S.expand(S.diff(Y*phi,Y)-Y**2*(Y-p)**2/4)==0
assert S.cancel(phi/(Y*(Y-p))-(6*Y**2-9*p*Y+p*p+p**3/(Y-p))/120)==0
print("weighted primitive and three-fixed-root interpolation identity verified")

q=653
K=F.fmpz_mod_poly_ctx(q);X=K([0,1])
G=K([-1,20,-120,300,-330,132])
inners=[66,178,327,476,588]
assert G.degree()==5 and all(G(y)==0 and G.derivative()(y)!=0 for y in inners)
assert len({0,1,*inners})==7
def iv(x):return pow(int(x)%q,-1,q)
def mul(xs):
    a=1
    for x in xs:a=a*int(x)%q
    return a
data={k:[[],[],[]]for k in ["first","second"]}
for al,ga in combinations(inners,2):
    ss=(al+ga)%q;rr=al*ga%q
    P=X*X-ss*X+rr
    pv=lambda y:int(P(y))
    for e in inners:
        if e in [al,ga]:continue
        for p in inners:
            if p in [al,ga,e]:continue
            quiet=[x for x in inners if x not in [al,ga,e,p]][0]
            for k in data:
                pivots,quietvalues,cubicleaders=data[k]
                if k=="first":
                    t=e;d=P(p)*(-4*p+6*t)-p*p*(2*t-p)
                    u=-p*rr*(2*t-p)*iv(d)%q
                    l=pv(p)*(3*p*p-4*p*(u+t)+6*u*t)*iv(t*p*p*(p-2*u))%q
                    s=u
                else:
                    u=e;d=2*u*(2*p*p-3*p*ss+3*rr)-p*(3*p*p-4*p*ss+4*rr)
                    t=-(2*u-p)*p*rr*iv(d)%q
                    l=-pv(t)*iv(t*t)%q
                    s=t
                qc=t*p*u*iv(t*(p-2*u))%q
                ql=((t-p)*(p-2*u)-p*u)*iv(t*(p-2*u))%q
                R3=l*X*X*(X-p)+P*(qc+ql*X)
                assert R3.degree()==3
                c=R3.leading_coefficient()
                M,rem=divmod(R3,X-s);M*=iv(c)
                assert not rem and M.degree()==2 and M.leading_coefficient()==1
                assert M.gcd(M.derivative()).degree()==0
                assert all(M(r0)!=0 for r0 in [0,t,u,p,al,ga,quiet])
                v=l*X*(X-p*iv(2))+(1-p*iv(2*t))*P
                lin,rem=divmod(v,X-s)
                assert not rem
                gg=(X-e)*P
                xx,rem=divmod(K([1])-gg*iv(gg(p)),X-p)
                assert not rem
                LL=(6*X*X-9*p*X+p*p+p**3*xx)*iv(120)
                gate=(X-p)*M+4*LL*(-int(M[1])-2*X-4*lin*iv(c))
                assert gate.degree()==3
                assert gate.gcd(M*(X-p)*(X-t)*(X-u)*P*X).degree()==0
                yy=quiet
                fy=yy*(6*yy*yy-15*p*yy+10*p*p)*iv(120*(yy-p))
                D=(-int(M[1])-2*yy)-4*int(M(yy))*(yy-p*iv(2))*iv(yy*(yy-p))
                res=((yy-p)*int(M(yy))+4*fy*D)%q
                pivots.append(mul([d,t,p,p-2*u,t-u,p-t,p-u,l, pv(s),pv(p),gg(p),c,yy,yy-p,120]))
                quietvalues.append(res)
                cubicleaders.append(int(gate.leading_coefficient()))
for k,(a,b,c) in data.items():
    assert [len(a),len(b),len(c)]==[60,60,60]
    assert mul(a) and mul(b) and mul(c)
    print(k,len(b),"guard product",mul(a),"quiet obstruction product",mul(b),"degree-three leader product",mul(c))
