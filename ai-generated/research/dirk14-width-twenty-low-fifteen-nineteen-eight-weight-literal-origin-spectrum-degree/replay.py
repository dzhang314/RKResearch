#!/usr/bin/env python3
"""Exact all-ones completion pivot and bidegree accounting."""
from itertools import combinations, permutations
from math import comb, prod, isqrt
from typing import NamedTuple
import sys


class Bound(NamedTuple):
    den: int
    node: int
    head: int

    @property
    def numerator_node(self):
        return 15*self.den+self.node

    def __add__(self, other):
        return Bound(*(max(x,y) for x,y in zip(self,other)))

    def __mul__(self, other):
        return Bound(*(x+y for x,y in zip(self,other)))

    def power(self, n):
        return Bound(*(n*x for x in self))


def bidegrees():
    b=Bound
    intg=b(0,1,0)
    h=b(0,0,1)
    phi=b(3,-1,1)
    F=phi
    Jphi=phi*intg
    chi=phi*intg
    L,I=chi,chi*intg
    p0=b(2,0,1)
    Jp0=p0*intg
    H=Jphi+I*F
    Y=p0+H
    q=I*Y+Jp0
    assert L.numerator_node==45 and L.head==1
    assert q.numerator_node==136 and q.head==3

    # Each determinant selects exactly three head columns. Its node
    # multipliers have degrees 0+1+2; v and JP have degree 7 each.
    S=b(0,17,0)
    T,B=H*h*S,H*h.power(2)*S
    r5=T*B*intg
    assert (r5.numerator_node,r5.head)==(215,7)

    Xi=phi+F*chi
    Q=p0+Y*chi
    W=b(0,0,0)+F*intg
    cc=(Xi*Q*intg, Xi*intg+W*Q+Xi*Y*intg, W)
    E=cc[0]*T.power(2)+cc[1]*T*B+cc[2]*B.power(2)
    assert (E.numerator_node+2,E.head)==(441,11)

    # These marked determinants have one primitive interpolation column.
    # A coefficient of eta^j has a head bound lower by j.
    marked=H*h.power(2)*b(0,10,0)*b(1,0,0)*H*intg
    assert tuple(marked)==(13,11,6)
    M=marked*T.power(2)+b(marked.den,marked.node,marked.head-1)*T*B \
      +b(marked.den,marked.node,marked.head-2)*B.power(2)
    markrelation=b(3,0,1)*M*intg
    delta=H*h.power(2)*b(0,10,0)
    feedback=Xi*M+delta*E

    # Two weighted head columns (one H at most) or the masked last
    # row with a marked interpolation column. Both are affine in eta.
    def elim_affine(raw):
        return raw*T+b(raw.den,raw.node,raw.head-1)*B
    maskminor=elim_affine(H*h*b(3,0,1).power(2)*b(0,15,0))
    maskdiag_raw=b(6,0,2)*H*h*b(0,10,0)*b(7,2,2) \
                 +b(9,0,3)*H*h.power(2)*b(0,10,0)
    maskdiag=elim_affine(maskdiag_raw)
    assert (maskminor.numerator_node,maskminor.head)==(302,8)
    assert (maskdiag.numerator_node,maskdiag.head)==(404,10)
    assert markrelation.numerator_node==466
    assert (feedback.numerator_node,feedback.head)==(539,15)
    assert max(r5.numerator_node,markrelation.numerator_node,
               maskminor.numerator_node,maskdiag.numerator_node,feedback.numerator_node)==539
    assert max(r5.head,markrelation.head,maskminor.head,maskdiag.head,feedback.head)==15
    return (45,1),(136,3),(441,11),(539,15)


def gauss_pivot(p,direct):
    assert all(p%d for d in range(2,isqrt(p)+1))
    leg=lambda x: sum((-1)**(7+j)*comb(7,j)*comb(7+j,j)*pow(x,j,p) for j in range(8))%p
    roots=tuple(x for x in range(p) if leg(x)==0)
    assert len(roots)==7 and 0 not in roots
    inv=lambda x: pow(x%p,-1,p)
    def val(a,x):
        return sum(c*pow(x,j,p) for j,c in enumerate(a))%p
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                out[i+j]=(out[i+j]+u*v)%p
        return out
    def deriv(a):
        return [i*c%p for i,c in enumerate(a) if i]
    def f(a,first,d):
        other=(0,)+tuple(x for x in first if x!=a)
        if direct:
            cardinal=[1]
            for x in other:
                t=inv(a-x)
                cardinal=mul(cardinal,[-x*t,t])
            slope=val(deriv(cardinal),a)
            return val(deriv(mul([1+2*slope*a,-2*slope],mul(cardinal,cardinal))),d)
        cardinal=prod((d-x)*inv(a-x) for x in other)%p
        s=sum(inv(a-x) for x in other)%p
        sd=sum(inv(d-x) for x in other)%p
        return 2*cardinal*cardinal*(sd*(1-2*s*(d-a))-s)%p
    roles=0
    for first in combinations(roots,3):
        for d in roots:
            if d in first:
                continue
            ff=[f(a,first,d) for a in first]
            ll=[(a-d)*v%p for a,v in zip(first,ff)]
            if direct:
                lines=(ll,ff,[1,1,1])
                guard=sum((-1)**sum(i>j for k,i in enumerate(pi) for j in pi[k+1:])*
                          prod(lines[i][j] for i,j in enumerate(pi))
                          for pi in permutations(range(3)))%p
            else:
                guard=sum(ll[j]*ff[k]-ll[k]*ff[j] for j,k in ((1,2),(2,0),(0,1)))%p
            assert guard, (first,d)
            roles+=1
    assert roles==140
    print(f"{p}: unit all-ones affine completion pivot in all {roles} fourth roles.")


def main(direct):
    gauss_pivot(6709,direct)
    L,Q,N,M=bidegrees()
    print(f"Node/head degrees: {L} first cut, {Q} second cut, {N} no completion, {M} masked.")
    # Homogeneous norm factors, counting at most one unbounded node.
    early=(7*6*5*comb(4,2)-6*5*4*comb(3,2))*(45+3*68)
    singular=(comb(7,3)*4*3-comb(6,3)*3*2)*(72*15+80)
    fixed=4*(comb(7,3)*4*3-comb(6,3)*3*2)*(2*(6*15-1)+5*(20*15-1)+2*(38*15+30))
    print(f"Norm degree bounds: early {early}, singular {singular}, fixed {fixed}.")
    def geo(D,H):
        return 7**5*((L[0]*Q[1]+L[1]*Q[0])*H*H+2*L[1]*Q[1]*D*H)
    n,m=geo(*N),geo(*M)
    print(f"Geometric degree bounds: no completion {n}, masked {m}.")
    print(f"Total squarefree necessary degree at most {early+singular+fixed+n+m}.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    main(bool(sys.argv[1:]))
