"""Exact causal flags on four honest nodes with three exterior raw clocks."""
from functools import reduce
from itertools import combinations
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-complete"))
from certificate import K,roots,monic,J,ev,orbits,sp,rem,T,M,ZERO,ONE,lead,DT,det,norm,P0,tout
from flint import nmod_mpoly_ctx

def dk(ar):
    if len(ar)==1:return ar[0][0]
    return sum((-1)**i*c*dk([row[:i]+row[i+1:] for row in ar[1:]]) for i,c in enumerate(ar[0]))

def adj(ar):
    return [[(-1)**(i+j)*dk([row[:i]+row[i+1:] for k,row in enumerate(ar) if k!=j])
             for j in range(4)] for i in range(4)]

def first_two(N,s):
    ah=adj(N);assert dk(N)
    W=P0([0,1])
    for i in (0,1):
        k=[r[i] for r in N];v=[r[i] for r in ah]
        assert all(k)
        rest=[j for j in range(4) if j!=i];l,n,m=rest
        assert (k[l]*v[n]-k[n]*v[l])*v[m]*(s[n]-s[m])!=(k[n]*v[m]-k[m]*v[n])*v[l]*(s[l]-s[n])
        for j in rest:assert any(N[f][j]*k[g]!=N[g][j]*k[f] for f,g in combinations(rest,2))
        def aff(v):
            return [(s[j]-s[0])*(v[1]-v[0])-(s[1]-s[0])*(v[j]-v[0]) for j in (2,3)]
        assert any(aff([sum(N[j][l]*k[l] for l in range(4))/k[j] for j in range(4)]))
        vals=[k[j]*prod((P0(s[l])-W for l in range(4) if l!=j),start=P0(1)) for j in range(4)]
        am=[(P0(s[j])-W)*sum(N[j][l]*vals[l] for l in range(4))/k[j] for j in range(4)]
        p,q=aff(am); gg=p.gcd(q)
        for sj in s:
            factor=P0([-sj,1])
            while gg.degree()>0:
                h,r=gg.div(factor)
                if r:break
                gg=h
        assert gg.degree()==0

def common_result(h,N,s,d,add,mul,unit,z):
    # h is a homogeneous cofactor vector; no h_i is inverted.
    den=[reduce(mul,[h[j] for j in range(4) if i!=j]) for i in range(4)]
    L=[]
    for i in range(3):
        j,k=[k for k in range(3) if k!=i];q=unit/((s[i]-s[j])*(s[i]-s[k]))
        L.append([q*s[j]*s[k],-q*(s[j]+s[k]),q])
    def yields(mark):
        vals=[mul(h[j],reduce(add,[mul(z(N[j][i]*d[i]*(s[i] if mark else unit)/d[j]),den[i])
                                  for i in range(4)])) for j in range(3)]
        return [reduce(add,[mul(z(q[k]),v) for q,v in zip(L,vals)]) for k in range(3)]
    f,p=yields(False),yields(True)
    def pair(i,j):return add(mul(f[i],p[j]),-mul(f[j],p[i]))
    a=pair(0,2)
    return add(mul(a,a),-mul(pair(0,1),pair(1,2)))

def raw_unit(N,s,d,D,m,anchor):
    # Read mod 479 only after producing the actual monic degree-six anchor in K.
    p=479; w=44
    assert (131769*w**8-1197900*w**6+3314190*w**4-2689500*w*w+30625)%p==0
    def val(n):
        return sum(int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,j,p) for j,t in enumerate(n.w))%p
    c=nmod_mpoly_ctx.get(('a','b'),p);a,b=c.gens()
    def red(poly):
        ret={}
        for (i,j,k),t in poly.terms():
            ret[i,j]=(ret.get((i,j),0)+int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,k,p))%p
        return c.from_dict(ret)
    di=red(D);g=c.from_dict({(0,j):val(q) for j,q in enumerate(anchor.c)})
    assert g.degrees()==(0,6) and g.leading_coefficient()==1 and di.degrees()[0]==4 and di.leading_coefficient()==1
    tab=[[red(q) for q in row] for row in m]
    rd=lambda f:(f%di)%g
    h=[(-1)**i*dk([r[:i]+r[i+1:] for r in tab[:3]]) for i in range(4)]
    R=common_result(h,N,s,d,lambda f,v:rd(f+v),lambda f,v:rd(f*v),K(1),lambda n:c.constant(val(n)))
    inner=di.resultant(R,'a');full=g.resultant(inner,'b')
    assert full.total_degree()==0 and full
    return int(full(0,0))

def run(pi):
    a,*xx=[roots[k] for k in pi];s=[1-x for x in xx];t,c,y,x=s
    nd=[K(0),*roots,K(1)];f=monic(nd[:-1]);G=lambda u:J(f,u)
    def cardinal(k):
        l=monic(q for q in nd[:-1] if q!=k);return [(J(l,i)-G(i)*J(l,a)/G(a))/ev(l,k) for i in xx]
    def b(k):
        l=monic(q for q in nd if q!=k);return J(l,K(1))/ev(l,k)
    N=[cardinal(k) for k in xx]
    d=[1/prod((r-v for v in s if r!=v),start=K(1)) for r in s]
    sd=b(xx[2])*y*y*(y/x-K(3)/2)/(y-t);se=-b(xx[3])*x*x/(2*(x-t))
    first_two(N,s)
    cubic=[]
    for h in (0,1):
        m=[[P0(N[j][i])-(P0([0,s[i]-s[h]]) if i==j else 0) for j in range(4)] for i in range(4)]
        g=dk(m);assert g.degree()==3
        rd=lambda p:p.div(g)[1]
        co=[(-1)**i*dk([r[:i]+r[i+1:] for r in m[:3]]) for i in range(4)]
        R=common_result(co,N,s,d,lambda u,v:rd(u+v),lambda u,v:rd(u*v),K(1),P0)
        cubic.append(g.gcd(R).degree())
    assert cubic==[0,0]
    m=[[sp(N[j][i])-(T+M*sp(s[i]) if i==j else ZERO) for j in range(4)] for i in range(4)]
    D=det(m);D=rem(D*sp(1/lead(D)[1]));assert DT(D)[-1]==ONE
    ext=[sp(sd*d[3]*N[i][2]-se*d[2]*N[i][3]) for i in range(4)]
    tab=m+[ext];ns=[norm(D,det([r for j,r in enumerate(tab) if j!=k])) for k in range(4)]
    g=reduce(lambda u,v:u.gcd(v),ns)
    assert g.degree()==6 and g.c[-1]==K(1)
    d0=raw_unit(N,s,d,D,m,g)
    print('PASS',''.join(map(str,pi)),'first two raw; honest cubics 3->0; raw finite rank 24; det mod 479',d0)

if __name__=='__main__':
    for pi in orbits():run(pi)
