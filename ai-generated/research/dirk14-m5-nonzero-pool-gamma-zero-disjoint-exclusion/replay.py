#!/usr/bin/env python3
"""Fixed scalar pairs, quartic quotient units, and all live head-count exits."""
from itertools import permutations,combinations
from math import isqrt,comb
from algebra import Prime,Monic,lin,conv,integer_J,det_int,det_mod,ev,pt

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
G=[0]+D;DEN=840
PRIMES=(1237,1361,202751,202987)
def legendre(n):return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]
assert [56*c for c in D]==[i*legendre(7)[i] for i in range(1,8)]
assert H==[a+b for a,b in zip(legendre(6)+[0],legendre(7))]
EXPECTED={
  1237:((615,154,232),(39,202,379,847,730,481,666)),
  1361:((1320,1088,234),(976,1245,933,1173,440,728,243)),
  202751:((124749,14062,155588),(183934,124982,15585,167127,122702,4878,170011)),
  202987:((33195,143443,178625),(165858,170971,151192,87915,202630,196174,169135)),
}

def resultant(f,a,b,checked):
    a,b=pt(f,a),pt(f,b)
    assert len(a)>1 and len(b)>0
    n=len(a)-1;m=len(b)-1
    if m==0:return pow(b[0],n,f.p)
    AA=list(reversed(a));BB=list(reversed(b))
    rows=[[0]*i+AA+[0]*(m-i-1) for i in range(m)]
    rows+=[[0]*i+BB+[0]*(n-i-1) for i in range(n)]
    return checked(rows)

for p in PRIMES:
    assert DEN%p and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    f=Prime(p);roots=[r for r in range(p) if not lin(D,r)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert all(lin(H,r)%p for r in roots)
    pivots=[1,1,1];tests=[1]*7;n=0
    def det(rows):
        z=det_mod(rows,p)
        assert z==det_int(rows)%p
        return z
    def J(v):
        return [0]+[b*pow(j,-1,p)%p for j,b in enumerate(v,1)]
    def Jv(v,z):
        w=lin(J(v),z)%p
        assert w==integer_J(v,z)*pow(DEN,-1,p)%p
        return w
    def row(z,u,e):
        return [Jv([0]*j+u,z) for j in range(5)]+[e*lin(H,z)%p]
    def evalRow(z):
        return [pow(z,j,p) for j in range(5)]+[0]
    def dividedPrimitive(s,end):
        # J_x[(s(x)-s(y))/(x-y)](end) as a polynomial in y.
        return [sum(v*pow(end,k-j,p)*pow(k-j,-1,p)
                    for k,v in enumerate(s) if k>j)%p for j in range(len(s)-1)]
    x=[0,1]
    for a,b in permutations(roots,2):
        aa=[row(a,x,0),row(a,[0,0,1],0),row(a,[0,0,0,1],1)]
        bb=[row(b,[0,-a,1],0),row(b,[0,0,-a,1],1)]
        g1=det(aa+[row(b,x,0),row(b,[0,0,1],0),row(b,[0,0,0,1],1)])
        g2=det(aa+bb+[evalRow(b)])
        assert g1 and g2,(p,a,b,"earlier zero-clean determinant")
        pivots[0]=pivots[0]*g1%p;pivots[1]=pivots[1]*g2%p
        H5=aa+bb
        co=[(-1)**j*det([r[:j]+r[j+1:] for r in H5])%p for j in range(6)]
        assert all(sum(x*y for x,y in zip(r,co))%p==0 for r in H5)
        assert co[4] and all(lin(co[:5],r)%p for r in roots+[0,1])
        assert resultant(f,co[:5],[j*c%p for j,c in enumerate(co[1:5],1)],det)
        pivots[2]=pivots[2]*co[4]%p
        bp=[v*pow(co[4],-1,p)%p for v in co[:5]]
        B=Monic(f,bp);bx=B.x
        BE=lambda a:ev(B,list(map(B.cn,a)),bx)
        Pa=conv(conv(x,[-a,1]),bp);Pb=conv(Pa,[-b,1])
        da=BE(dividedPrimitive(Pa,a));db=BE(dividedPrimitive(Pb,b))
        Ax=B.mul(bx,B.sub(bx,B.cn(a)));AB=B.mul(Ax,B.sub(bx,B.cn(b)))
        assert all(B.norm(v) for v in (Ax,AB,da))
        Wa=B.mul(da,B.inv(Ax));Ua=B.inv(Wa)
        assert B.mul(Ua,Wa)==B.one
        Fj1=BE(J(conv(x,bp)));Fj2=BE(J(conv([0,0,1],bp)))
        F2=B.mul(Fj1,Wa);F3=B.mul(Fj2,Wa)
        assert F2[3]==0 and F2[2]
        fc=resultant(f,F2,F3,det);assert fc
        cc=B.mul(BE(G),Wa)
        assert cc[3]
        K=[c*pow(cc[3],-1,p)%p for c in cc]
        Ub=B.mul(B.mul(db,B.inv(AB)),Ua)
        Mr=[Ub[3],B.mul(Ub,bx)[3],B.mul(B.mul(Ub,bx),bx)[3]]
        M0,M1,M2=Mr
        def first(v):return next((g for g in v if g%p),0)
        h4=first(Mr);h5=M0*M2-M1*M1
        q=[(M2+K[2]*M1+K[1]*M0)%p,
           (M1+K[2]*M0)%p,M0]
        h6=resultant(f,q,K,det) if len(pt(f,q))>1 else resultant(f,K,q,det)
        g=BE(G);j=BE(J(conv([0,-a,1],bp)))
        h7=first(g[i]*j[k]-g[k]*j[i] for i,k in combinations(range(4),2))
        values=(F2[2],fc,cc[3],h4,h5,h6,h7)
        assert all(v%p for v in values),(p,a,b,values)
        tests=[d*v%p for d,v in zip(tests,values)];n+=1
    assert n==30 and (tuple(pivots),tuple(tests))==EXPECTED[p]
    print(f"{p}: {n} fixed pairs; clean rank products {tuple(pivots)}; head-count products {tuple(tests)}.")
print("Integer-cleared primitives and Bareiss agree with modular companion quotient gates.")
