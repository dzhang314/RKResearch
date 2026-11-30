#!/usr/bin/env python3
"""Check all four small symmetric sums by two units in one monic horizon quotient each."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import argparse
import json
from flint import nmod_poly

P=13
SUMS=((0,4,26),(1,2,28),(3,0,29),(4,0,28))


class Quadratic:
    def __init__(self, modulus, w, s):
        self.m,self.w,self.s=modulus,w,s
        self.zero=nmod_poly([0],P)
        self.one=nmod_poly([1],P)

    def const(self,a):
        if isinstance(a,int): a=nmod_poly([a],P)
        return a,self.zero

    def add(self,a,b):
        return (a[0]+b[0],a[1]+b[1])

    def sub(self,a,b):
        return (a[0]-b[0],a[1]-b[1])

    def mul(self,a,b):
        x,y=a
        z,t=b
        return ((x*z-self.w*y*t)%self.m,(x*t+y*z+self.s*y*t)%self.m)

    def pow(self,a,n):
        w=self.const(1)
        for _ in range(n): w=self.mul(w,a)
        return w

    def norm(self,e):
        a,b=e
        return (a*a+self.s*a*b+self.w*b*b)%self.m


def raw_contact(E,z,u,v):
    add,sub,mul,pow,C=E.add,E.sub,E.mul,E.pow,E.const
    def m(*a):
        s=C(1)
        for x in a: s=mul(s,x)
        return s
    def scale(a,x):return mul(C(a),x)
    def ar(t,x):
        return add(sub(scale(2,m(pow(t,2),sub(t,C(1)))),
            scale(2,m(t,sub(t,C(2)),sub(scale(2,t),C(1)),x))),
            m(sub(t,C(2)),pow(sub(t,C(1)),2),pow(x,2)))
    def leg(j,x):
        if j==0:
            return sub(add(sub(scale(20,pow(x,3)),scale(30,m(z,pow(x,2)))),
                scale(12,m(pow(z,2),x))),pow(z,3))
        return add(sub(add(sub(scale(70,pow(x,4)),scale(140,m(z,pow(x,3)))),
            scale(90,m(pow(z,2),pow(x,2)))),scale(20,m(pow(z,3),x))),pow(z,4))
    def det(a,b,c):
        return add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),
            mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),
            mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))))
    def D(j,a,b):
        xs=[add(C(1),scale(i,a)) for i in range(3)]
        t=[ar(a,x) for x in xs]
        r=[ar(b,sub(z,x)) for x in xs]
        return det([pow(x,2) for x in t],[mul(x,y) for x,y in zip(t,r)],[leg(j,x) for x in xs])
    return add(mul(D(0,u,v),D(1,v,u)),mul(D(1,u,v),D(0,v,u)))


def read_one(p,q,f,s,k,n):
    full=[0]*(f.degrees()[2]+1)
    for (a,b,c),d in f.terms():
        assert b==0
        full[c]+=int(d)*s**int(a)
    assert full[:k]==[0]*k and full[k] and full[k+n] and not any(full[k+n+1:])
    fc=full[k:k+n+1]
    L=fc[-1]
    assert L%P
    lifted=[c*L**(n-1-i) for i,c in enumerate(fc[:-1])]+[1]
    h=nmod_poly(lifted,P)
    assert h.degree()==n and h.leading_coefficient()==1
    zz=nmod_poly([0,pow(L,-1,P)],P)

    def read(A):
        pol=nmod_poly([],P)
        for (a,b,c),d in A.terms():
            assert b==0
            pol+=int(d)*pow(s,a,P)*pow(zz,c,h)
        return pol%h
    def inv(a):
        d,g,_=a.xgcd(h)
        assert d.is_one() and (a*g)%h==nmod_poly([1],P)
        return g%h
    def coeff(a):
        return [int(a[i])%P for i in range(n)]

    assert sum((c*pow(zz,i,h) for i,c in enumerate(fc)),nmod_poly([],P))%h==nmod_poly([],P)
    p,q=list(map(read,p)),list(map(read,q))
    def wedge(i,j): return (p[i]*q[j]-p[j]*q[i])%h
    m=( (wedge(3,0)+wedge(2,1))*wedge(3,2)-wedge(3,1)**2 )%h
    N=(wedge(3,1)*wedge(3,0)-wedge(3,2)*wedge(2,0))%h
    im=inv(m)
    w=(im*N)%h
    E=Quadratic(h,w,s)
    U=(E.zero,E.one)
    V=(nmod_poly([s],P),-E.one)
    assert E.mul(U,V)==E.const(w)
    for a in (p,q):
        assert sum((t*pow(w,i,h) for i,t in enumerate(a)),nmod_poly([],P))%h==E.zero
    D=raw_contact(E,E.const(zz),U,V)
    assert D==raw_contact(E,E.const(zz),V,U)
    assert D[1]==E.zero
    norm=E.norm(D)
    iD=inv(norm)
    print(f'S={s}: removed z^{k}, monic degree {n}, L mod 13={L%P}, '
          f'minor degree {m.degree()}, raw norm degree {norm.degree()}; both exact unit products')
    return {"sum":s,"stripped_z_power":k,"degree":n,"horizon_coefficients":fc,
            "minor":coeff(m),"minor_inverse":coeff(im),"w":coeff(w),
            "raw_contact":coeff(D[0]),"raw_norm":coeff(norm),"raw_norm_inverse":coeff(iD)}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    spec=spec_from_file_location('strict_sdirk7_w_projection',Path(__file__).with_name('generate-aa-w-projection.py'))
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    prim,bare,f,_=m.data(a.research.resolve())
    receipt=[read_one(prim,bare,f,*c) for c in SUMS]
    blob=json.dumps({"prime":P,"fibers":receipt},indent=2)+"\n"
    if a.write:a.write.write_text(blob,encoding='utf-8')
    if a.verify:assert a.verify.read_text(encoding='utf-8')==blob


if __name__=='__main__':
    main()
