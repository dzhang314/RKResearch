#!/usr/bin/env python3
"""Small exact checks for the headless-third late-cut closure. Run one branch."""
import sys
import sympy as s

x,k,g=s.symbols('x k g')
K=s.QQ.frac_field(k)
poly=lambda f:s.Poly(f,x,domain=K)
X=poly(x)
R=poly(x*x-s.Rational(6,5)*x+s.Rational(3,10))
F=poly(x*x*(x-1)*(5*x-3)/20)
p4=poly(x*(x-1))*R
P=F+p4.mul_ground(k)
JP=P.integrate()
Z=(4*k+1)*(2*k-1)
d=k*(7*k-2)/Z
LP=poly(((8*k-3)*x+2-7*k)/5)
v=poly(x-d)*p4
H=poly((268*k**4-132*k**3-168*k**2-2*k+9)*x*x+
       (-516*k**4+260*k**3+303*k**2+3*k-10)*x+
       246*k**4-129*k**3-132*k**2)
num=lambda v:s.fraction(s.cancel(v))[0]
def monic_gcd(ps,t):
    return s.Poly(s.gcd_list(ps),t,domain=s.QQ).monic().as_expr()

def repeat_d():
    gd=s.factor((X*P).integrate().eval(d)/JP.eval(d))
    xi=-LP.eval(g)/(-Z/5)
    n1=num(H.eval(gd))
    n2=num((v.integrate().eval(d)-xi*JP.eval(d)).subs(g,gd))
    assert monic_gcd([n1,n2],k)==k

def repeat_g():
    e=s.cancel(JP.integrate().eval(g)/g**3)
    co=s.expand(e).coeff(k)
    cc=e.subs(k,0)
    assert monic_gcd([num(co),num(cc)],g)==1
    kg=s.cancel(-cc/co)
    n1=num(H.eval(g).subs(k,kg))
    n2=num(JP.integrate().integrate().eval(g).subs(k,kg))
    assert monic_gcd([n1,n2],g)==g

def second_root():
    U=s.cancel(P.eval(d))
    invF=poly(-80*(80*x-51)/9)
    assert (F*invF).rem(R)==poly(1)
    def fit(I):
        T=(I*invF).rem(R)
        return T+R.mul_ground(s.cancel((I.eval(d)/U-T.eval(d))/R.eval(d)))
    Q=fit(v.integrate())
    M=fit((X*P).integrate())
    G0=poly((7*k+5*x-2)/(2*(4*k+1)))
    assert (X*P).integrate()-v.integrate().mul_ground(k-s.Rational(1,2))==G0*JP
    assert M-Q.mul_ground(k-s.Rational(1,2))==G0*LP
    assert (Q*JP-LP*v.integrate()).exquo(X*X*R*poly(x-d))==H.mul_ground(
        (4*k+1)/(300*(k-1)*(k+1)**3))
    assert s.cancel(H.eval(1)+(k-1)*(k+1)**2*(2*k-1))==0
    Dmod=(JP*R*poly(x-d)).rem(H)
    conditions=[]
    for f in (X*X*P,X*v):
        Jf=f.integrate()
        Nmod=(Jf*LP-JP*fit(Jf)).rem(H)
        n0,n1=(Nmod.nth(i) for i in (0,1))
        d0,d1=(Dmod.nth(i) for i in (0,1))
        conditions.append(num(n1*d0-n0*d1))
    A=s.cancel(H.eval(0)/(3*k*k))
    B0=s.cancel(s.Rational(100,3)*H.resultant(R))
    product=k**6*(k-1)**4*(k+1)**10*A**2*B0
    assert monic_gcd(conditions,k)==s.Poly(product,k,domain=s.QQ).monic().as_expr()

if __name__=='__main__':
    branch=sys.argv[1]
    {'repeat-d':repeat_d,'repeat-g':repeat_g,'second-root':second_root}[branch]()
    print('Headless-third closure:',branch,'PASS')
