#!/usr/bin/env python3
"""Five-grid primitive compatibility determinant, two independent exact modes."""
import itertools
import sys

D = [1, -27, 225, -825, 1485, -1287, 429]
PRIMES = (1237, 1361)
EXPECTED = (1119, 1324)


def direct(p):
    def ev(a, t):
        z = 0
        for v in reversed(a):
            z = (z*t+v) % p
        return z

    def divide_linear(a, t):
        b = [0]*(len(a)-1)
        b[-1] = a[-1] % p
        for k in range(len(b)-2, -1, -1):
            b[k] = (a[k+1]+t*b[k+1]) % p
        assert (a[0]+t*b[0]) % p == 0
        return b

    def primitive(a, s):
        return [0]*(s+1) + [v*pow(k+s+1,-1,p) % p for k,v in enumerate(a)]

    def rem(a, b):
        a = [v%p for v in a]
        inv = pow(b[-1],-1,p)
        while len(a)>=len(b):
            offset = len(a)-len(b)
            lead = a[-1]*inv%p
            for i,v in enumerate(b):
                a[offset+i]=(a[offset+i]-lead*v)%p
            assert a[-1]==0
            a.pop()
        return a+[0]*(len(b)-1-len(a))

    def det(a):
        n=len(a)
        a=[r[:] for r in a]
        result=1
        for i in range(n):
            j=next((j for j in range(i,n) if a[j][i]%p),None)
            if j is None:
                return 0
            if j!=i:
                a[i],a[j]=a[j],a[i]
                result=-result
            x=a[i][i]%p
            result=result*x%p
            inv=pow(x,-1,p)
            for k in range(i+1,n):
                scale=a[k][i]*inv%p
                for l in range(i,n):
                    a[k][l]=(a[k][l]-scale*a[i][l])%p
        return result%p

    roots=[r for r in range(p) if ev(D,r)==0]
    assert len(roots)==6
    product=1
    for r,t in itertools.permutations(roots,2):
        P=divide_linear(D,r)
        Z=divide_linear(P,t)
        a,b=primitive(Z,1),primitive(Z,2)
        cols=[rem([0]*k+a,P) for k in range(3)]+[rem([0]*k+b,P) for k in range(2)]
        minor=det([[col[i] for col in cols] for i in range(5)])
        assert minor!=0
        product=product*minor%p
    return product


def standard(p):
    import sympy as s

    x=s.symbols("x")
    Dp=s.Poly(sum(a*x**i for i,a in enumerate(D)),x,modulus=p)
    roots=[r for r in range(p) if int(Dp.eval(r)) % p==0]
    assert len(roots)==6 and Dp.degree()==6
    product=1
    for r,t in itertools.permutations(roots,2):
        P=Dp.exquo(s.Poly(x-r,x,modulus=p))
        Z=P.exquo(s.Poly(x-t,x,modulus=p))
        assert P.degree()==5 and Z.degree()==4

        def prim(k):
            return s.Poly.from_dict(
                {(j+k+1,):int(a)*pow(j+k+1,-1,p)%p for (j,),a in Z.terms()},
                x,modulus=p
            )

        a,b=prim(1),prim(2)
        cols=[(a*s.Poly(x**k,x,modulus=p)).rem(P) for k in range(3)]
        cols += [(b*s.Poly(x**k,x,modulus=p)).rem(P) for k in range(2)]
        minor=int(s.Matrix([[int(c.nth(i)) for c in cols] for i in range(5)]).det())%p
        assert minor!=0
        product=product*minor%p
    return product


def main():
    mode=sys.argv[1] if len(sys.argv)>1 else "standard"
    assert mode in ("standard","direct")
    for p,e in zip(PRIMES,EXPECTED):
        assert 429%p!=0 and all(j%p!=0 for j in range(1,8))
        product=(standard if mode=="standard" else direct)(p)
        assert product==e
        print(f"Fixed five-grid primitive compatibility at all 30 ordered roles modulo {p}: nonzero determinant product {product}.")


if __name__=="__main__":
    main()
