"""Exact star two-hole parents over Q[u]/(u^3-4u^2-u+2). python-flint 0.9.0."""
from flint import fmpq_mpoly_ctx, fmpq as Q, fmpq_poly, fmpz, nmod_poly
from hashlib import sha256

C = fmpq_mpoly_ctx.get(('u','g','s','X'), ordering='lex')
u,g,s,X = C.gens()
cu = u**3-4*u*u-u+2


def red(f):
    return f % cu


def subst(f, j, value):
    out = C.constant(0)
    for power, a in f.to_dict().items():
        mon = C.term(a, tuple(v if i != j else 0 for i, v in enumerate(power)))
        out += mon * value**power[j]
    return red(out)


def coeff(f, j, n):
    return C.from_dict({tuple(v if i != j else 0 for i, v in enumerate(e)):a
                        for e,a in f.to_dict().items() if e[j] == n})


def parents():
    ell = lambda z: z**4-2*z**3+Q(9,7)*z*z-Q(2,7)*z+Q(1,70)
    h4 = lambda z: (-z**3+9*z*z-18*z+6)/8
    e2 = lambda z: z*z-4*z+2
    y = (3*s-1)/2
    L = 2*(X-3)*ell(g*X) % e2(X)
    D = (ell(g*X)-L*h4(X)) // e2(X)
    assert D*e2(X) == ell(g*X)-L*h4(X) and D.degrees()[3] == 2
    # Normalize H4 and physical H by E and 8*g^3 without introducing poles.
    head = h4(X) + e2(X)*(X-s)/8
    tap = -2*coeff(head,3,0)-2*coeff(head,3,1)-Q(4,3)*coeff(head,3,2)
    assert head.degrees()[3] == 2 and tap == (5-s)/3
    E = 4*subst(D,3,s)*tap+subst(L,3,y)
    U = coeff(D,3,2)*(s+y)+coeff(D,3,1)
    assert U*(y-s) == subst(D,3,y)-subst(D,3,s)
    b = X*X-4*g*X+2*g*g
    h = E*(-X**3+9*g*X**2-18*g*g*X+6*g**3)+8*U*b*(X-g*s)
    P = b*(X-g*s)*(X-g*y)
    x,c,k = 1-g,1-g*(1+u),1+2*u-u*u
    W = red(k*subst(P,3,c)+2*subst(P,3,x))
    R = red(2*subst(h,3,c)-k*subst(h,3,x))
    m = [sum((coeff(h,3,i)/Q(1+j+i) for i in range(4)),C.constant(0)) for j in range(5)]
    M = m[0]*(m[2]*m[4]-m[3]**2)-m[1]*(m[1]*m[4]-m[2]*m[3])+m[2]*(m[1]*m[3]-m[2]**2)
    assert [(f.degrees()[1],f.degrees()[2]) for f in (W,R,M)] == [(4,2),(7,3),(21,9)]
    return W,R,M


def reduced(f,p,root):
    co = [0]*(f.degrees()[1]+1)
    for (i,j,h,z),a in f.to_dict().items():
        assert h == z == 0 and int(a.q) % p
        co[j] += int(a.p)*pow(int(a.q),-1,p)*pow(root,i,p)
    return nmod_poly([v%p for v in co],p)


def digest(v):
    return sha256((';'.join(','.join(map(str,f)) for f in v)).encode()).hexdigest()


def main():
    f3 = fmpq_poly([2,-1,-4,1])
    assert f3.factor()[1] == [(f3,1)]
    W,R,M = parents()
    print('source (gamma,s) degrees: (4,2), (7,3), (21,9)')
    F = red(W.resultant(R,2))
    G = red(W.resultant(M,2))
    assert F.degrees() == (2,26,0,0) and G.degrees() == (2,78,0,0)
    print('two original-field s-resultants: gamma degrees 26, 78 (both caps attained)')
    for p,t in ((193,88),(977,754),(1031,316)):
        assert fmpz(p).is_prime() and (t**3-4*t*t-t+2)%p==0 and (3*t*t-8*t-1)%p
        a,b = reduced(F,p,t), reduced(G,p,t)
        h,v,w = a.xgcd(b)
        assert (a.degree(),b.degree())==(26,78) and h==1 and a*v+b*w==1
        seq = [[int(c) for c in f.coeffs()] for f in (a,b,v,w)]
        print(f'p={p}, u={t}, leading={(seq[0][-1],seq[1][-1])}, gcd=1, Bezout digest={digest(seq)}')


if __name__=='__main__':
    main()
