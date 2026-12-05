"""Actual sixth-grade polynomial certificates; exact divisions in the common characteristic-zero number field."""
from pathlib import Path
from math import prod
import runpy
src=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s=src['s'];R,x,q,red=(s[k] for k in ('R','X','rat','red'));O,U=R.zero,R.one
def solve(rows,rhs):
    n=len(rows);M=[[*row,y] for row,y in zip(rows,rhs)]
    for i in range(n):
        k=next(j for j in range(i,n) if M[j][i]);M[k],M[i]=M[i],M[k]
        d=M[i][i];assert red(d);M[i]=[y.exquo(d) for y in M[i]]
        for j in range(n):
            if j!=i:
                a=M[j][i];M[j]=[z-a*w for z,w in zip(M[j],M[i])]
    return [r[-1] for r in M]
def F(z):return z*(132*z**5-330*z**4+300*z**3-120*z**2+20*z-1)
def P(z):return q(1,4)*z*z*(z-2)
def B(z):return (z-2)*P(z)
def J(z):return q(1,48)*z**3*(3*z*z-15*z+20)
def L(z):return -q(5,4)*(z+z*z*q(1,5)-q(26,15))+q(4,3)
def chi(z,v):return J(z)+L(z)*v
def check(t):
    sc=q(2,5)*t;a,b,c=[rr.exquo(sc) for rr in s['gauss'](t)];assert b==q(5,4)
    # Order among outer roots has no effect.
    base=[O,U,2*U,a,c];ls=[U,2*U,a,c,b];I=range(5)
    V={r:P(r) for r in [U,a,c]};V.update({O:O,2*U:U,b:q(25,256)})
    H={r:chi(r,V[r]) for r in [U,a,c]};H.update({O:O,2*U:q(1,3),b:q(-25,384)})
    k=q(4,5)*(H[b]-chi(b,V[b]));assert k==-q(375,1024)
    A=[[V[r]*(r-2)*r**j for j in range(3)]+[H[r],r*H[r]] for r in ls]
    def qs(y):
        ca=solve(A,y);return sum(ca[j]*x**j for j in range(3)),ca[3]+ca[4]*x
    Q,D=qs([F(sc*r) for r in ls]);vd=(x-2)*Q+L(x)*D;vn=F(sc*x)-J(x)*D
    small=[e.exquo(x-2) for e in (vd,vn)]
    assert [e.degree() for e in small]==[2,5] and [red(e).degree() for e in small]==[2,5]
    assert red(small[0]).gcd(red(small[1])).degree()==0
    hn=J(x)*vd+L(x)*vn;Hn=hn-q(4,3)*vn;dn=(x-2)*vn-B(x)*vd
    rho=[]
    for i in I:
        qt,dl=qs([U if i==j else O for j in I]);rho.append((x-2)*vn*qt+hn*dl)
    M=prod(x-r for r in base);guard=M*M*(x-2)**2
    result=[]
    for op in (0,1):
        # Inputs chi and Z(Z-2I)v have values constant across the exceptional fibre.
        fvals=([H[r] for r in base] if op==0 else [r*(r-2)*V[r] for r in base])
        cs=solve([[r**k if k else U for k in I] for r in base],fvals);S=sum(y*x**i for i,y in enumerate(cs))
        assert not cs[0]
        def mom(r,v,h,n):
            integral=sum(q(1,i+1)*r**(i+1)*cs[i] for i in I)
            return (integral*n+2*cs[1]*v+cs[2]*q(4,3)*v+cs[3]*(2-r)*v+
                    cs[4]*q(4,5)*(h-(r*r-2)*v)+(v if op==0 else -q(2,3)*v))
        uk=[mom(r,V[r],H[r]-q(4,3)*V[r],U) for r in ls]
        fw=hn if op==0 else x*(x-2)*vn
        E=dn*(mom(x,vn,Hn,vd)-sum(g*y for g,y in zip(rho,uk)))-k*rho[-1]*(fw-S*vd)
        assert E.degree()==17
        Z=E.exquo(guard);assert Z.degree()==5 and red(Z).degree()==5
        result.append(red(Z))
    assert result[0].gcd(result[1]).degree()==0
def main():
    for t in s['roots']:check(t)
    print('All five algebraic donors: exact denominator/numerator common collision removed; residual degrees 2 and 5 remain coprime at the good place.')
    print('For both original sixth-grade extensions, a degree-12 collision product divides the degree-17 equation exactly in characteristic zero.')
    print('The remaining two quintics retain full degree and are coprime modulo 10000019 for each donor. All two-outer prefixes are excluded.')
if __name__=='__main__':main()
