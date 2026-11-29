#!/usr/bin/env python3
from itertools import permutations
from math import prod

def suite(prime):
    inv=lambda n:pow(n%prime,-1,prime)
    L=lambda x:(42*x**4-84*x**3+56*x*x-14*x+1)%prime
    rr=[n for n in range(prime) if L(n)==0]
    assert len(rr)==4 and not (0 in rr or 1 in rr)
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]=(c[i+j]+x*y)%prime
        return c
    def poly(nodes):
        p=[1]
        for x in nodes: p=mul(p,[-x,1])
        return p
    def J(p): return [0]+[x*inv(i) % prime for i,x in enumerate(p,1)]
    def val(p,x): return sum(a*pow(x,i,prime) for i,a in enumerate(p))%prime
    out=[]
    for u,v,w,q in permutations(rr):
        F=poly([0,u,v])
        jf,jxf=J(F),J([0]+F)
        Uq=poly([1,1,q,q])
        I=lambda jp:val(J(mul(jp,Uq)),1)
        ip,ix=I(jf),I(jxf)
        jstar=lambda x:(ix*val(jf,x)-ip*val(jxf,x))%prime
        ju=J(poly([0,0,u,u]))
        d=(val(ju,v)*jstar(u)-val(ju,u)*jstar(v))%prime
        assert d!=0
        out.append(d)
        print(prime,u,v,w,q,d)
    assert len(out)==24
    print("roots/product",prime,rr,prod(out)%prime)
for p in (227,373):
    suite(p)
