#!/usr/bin/env python3
"""Both-repeated three-carrier chart: disjoint exact matrices + perfect-match Jacobi."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from itertools import permutations
from math import prod,lcm,gcd
from time import monotonic
import flint
path=Path(__file__).resolve().parents[1]/'erk11-q10-dormant8-calibrated-carrier-clock'/'replay_erk11_dormant8_calibrated_carrier_clock.py'
ss=spec_from_file_location('erk11',path);u=module_from_spec(ss);ss.loader.exec_module(u)
a,b,x=u.C.gens();aa,bb=u.aa,u.bb;O=u.zero0
P=flint.fmpq_poly;Z=flint.fmpz_poly;F=flint.fmpq
keys=[(0,1,3,4),(0,1,3,5),(0,2,3,4)]
def triple():
    d=1-b;h=a/2;e=1-b/2;W=x*x*(x-a)**2;V=(1-x)**2*(x-d)**2
    P0,Q0=u.prim(W),u.it(V)-u.prim(V)
    wp,vp=W.derivative('s'),V.derivative('s')
    L,R=(x*wp,-wp),(x*vp,-vp)
    PL,QR=(x*W-P0,-W),(-x*V-Q0,V)
    # Terms in the order 1,z,w,zw, without using z w to solve linear equations.
    mul=lambda L,R:[L[0]*R[0],L[1]*R[0],L[0]*R[1],L[1]*R[1]]
    it=lambda p:u.dcol(u.it(p))
    mom=[[it(x**j*v) for v in mul(L,R)] for j in range(3)]
    r0=[it((x-e)*v) for v in mul(L,QR)]
    r1=[it((x-h)*v) for v in mul(PL,R)]
    k=u.dcol(210*sum((a**i*u.N[i][j]*d**j for i in range(5) for j in range(5)),u.zero))
    r2=[k*it(v) for v in mul(PL,QR)];r2[0]-=aa**4*bb**4/900
    rows=mom+[r0,r1,r2]
    assert all(row[1]==row[2] for row in mom)
    H=u.mdet([(row[0],row[1],row[3]) for row in mom])
    def det(A):
        return sum(((-1)**sum(i>j for d,i in enumerate(c) for j in c[d+1:])*
                    prod(row[i] for row,i in zip(A,c)) for c in permutations(range(4))),O)
    polys=[det([rows[i] for i in T]) for T in keys]
    assert H.degrees()==(6,6) and [g.degrees() for g in polys]==[(9,9),(12,13),(9,9)]
    return H,polys
def exact_norms(H,Fs):
    const=1152921504606847009
    norms=[]
    for key,B,d in zip(keys,Fs,[108,150,108]):
        A0,B0=map(u.ints,(H,B))
        assert u.native_eval_interpolate(u.as_arrays(A0),u.as_arrays(B0),const)==u.mpoly_result(A0,B0,const)
        r=u.norm(H,B,'complete disjoint both-repeat width '+str(key),cap=90)
        assert r.degree()==d
        norms.append(r)
    earlier=norms[0].gcd(norms[1])
    assert earlier.degree()==24 and sorted((f.degree(),m) for f,m in earlier.factor()[1])==[(4,1),(20,1)]
    assert earlier.gcd(norms[2]).degree()==0
    p=17;K=flint.fmpz_mod_poly_ctx(p)
    r=[K([int(v%p) for v in c.coeffs()]) for c in norms]
    assert [k.degree() for k in r]==[108,150,108]
    assert r[0].gcd(r[1]).gcd(r[2])==K([1])
    print('disjoint exact degrees 108,150,108; first-two common degree 24; all-three common degree 0')
    return r

def canonical(Q):
    vals=[F(c) for c in Q.coeffs()]
    L=lcm(*[int(v.denominator) for v in vals]);A=[int(v*L) for v in vals]
    m=gcd(*A)*(1 if A[-1]>0 else -1)
    return [a//m for a in A]

def jacobi():
    X=P([0,1]);R4=P([1,-14,56,-84,42]);R5=P([-1,20,-120,300,-330,132])
    def it(Q):return sum((c/(i+1) for i,c in enumerate(Q.coeffs())),F(0))
    assert R4(1-X)==R4 and R5(1-X)==-R5
    assert all(it(X*(1-X)*X**j*Q)==0 for Q in [R4,R5] for j in range(4))
    Q,R=divmod(8*(R5(X)*R4(X/2)-R5(X/2)*R4(X)),X)
    assert R.is_zero() and list(map(int,Q.coeffs()))==[24,-384,2632,-9720,20973,-27090,20496,-8316,1386]
    V0=Z(list(map(int,Q.coeffs())))
    nodes=range(9)
    vals=[V0.resultant(Z(list(map(int,(R5+i*R4).coeffs())))) for i in nodes]
    project=sum((v*prod((X-j)/(i-j) for j in nodes if j!=i) for i,v in zip(nodes,vals)),P())
    coeff=canonical(project)
    assert coeff==[31138569,-150701166,211271046,-114018492,78459211,-15432746,7089124,72404556,17849034]
    K=flint.fmpz_mod_poly_ctx(13)
    V=K([c%13 for c in coeff]);W=V(-K.gen())
    assert V.degree()==W.degree()==8 and V[8]==W[8]==8
    assert K([1,4,3,7,11,4,6,10])*V+K([1,9,3,6,11,9,6,3])*W==K([1])
    print('perfect matching Jacobi doubling: exact degree-eight norm, degree-preserving Bezout mod 13')
def main():
    assert flint.__version__=='0.9.0'
    t=monotonic()
    exact_norms(*triple())
    jacobi()
    print('all both-repeated matching counts covered, replay %.2f s'%(monotonic()-t))
if __name__=='__main__':main()
