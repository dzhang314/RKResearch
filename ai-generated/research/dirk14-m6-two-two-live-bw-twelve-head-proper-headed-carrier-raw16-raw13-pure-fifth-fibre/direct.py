"""Independent exact integral coefficients, subset determinants, and guarded quotient arithmetic."""
from arithmetic import *
from constants import *

def interpolate(nodes,values):
    ans=[]
    for j,(a,b) in enumerate(zip(nodes,values)):
        t=[b]
        for i,c in enumerate(nodes):
            if j!=i:
                t=scale(mul(t,[-c,1]),numdiv(1,a-c))
        ans=add(ans,t)
    return ans

def data(x):
    q=x*x-4*x+1
    y=-x*(x+1)/q
    a=x**4-11*x**3+38*x*x-43*x+3
    u=-2*(x+1)*(2*x-5)*(x*x-3*x+1)/a
    r3=x**3-4*x*x+6*x-5
    w=(2*x-5)*q/(3*r3)
    c3=evaluate(C3,x)
    rho=-(x-3)*(x-2)*(x-1)**3*(x+1)*c3**2/(
        (2*x-1)*(x*x-2*x-1)*(5*x*x-14*x+5)*r3*(x**4-5*x**3+10*x*x-19*x+25))-1
    nodes=(1,x,y,u)
    p3=mul([0,1],mul([-1,1],[-x,1]))
    p4=mul(p3,[-y,1])
    p5=mul(p4,[-u,1])
    L=I(p3)
    N=w*evaluate(p4,u)-evaluate(L,u)
    bs=(-evaluate(L,1),evaluate(L,x)/rho,-evaluate(L,y),N)
    J=I(p5); K=I([0]+p5)
    E1=[-evaluate(J,z)/b for z,b in zip(nodes,bs)]
    E2=[-evaluate(K,z)/b for z,b in zip(nodes,bs)]
    a2=interpolate(nodes[:3],E1[:3])
    assert not (evaluate(a2,u)-E1[3])
    a3=interpolate(nodes,E2)
    # All weighted shifted R samples are zero at x for the first lift;
    # for the second lift use exactly the effective charge-canceled value.
    B=interpolate((0,*nodes),(0,*[z*(z-x)*b for z,b in zip(nodes,bs)]))
    U=interpolate((0,*nodes),(0,*[z*b for z,b in zip(nodes,bs)]))
    JB,JU=I(B),I(U)
    rB=interpolate(nodes,[evaluate(JB,z)/b for z,b in zip(nodes,bs)])
    rU=interpolate(nodes,[evaluate(JU,z)/b for z,b in zip(nodes,bs)])
    hull=[0]+p5
    ds=[exact(sub(mul(a2,K),mul(a3,J)),hull),
        exact(add(mul(a2,JB),mul(rB,J)),hull),
        exact(add(mul(a2,JU),mul(rU,J)),hull)]
    return nodes,J,K,a2,a3,rB,ds,hull

def coefficients(A):
    d=[1]
    A=[c if isinstance(c,RatX) else RatX(c) for c in A]
    for a in A:
        d=mul(d,exact(a.d,gcd(d,a.d)))
    return [mul(x.n,exact(d,x.d)) for x in A],d

def resultant(A,B):
    """Padded 3-by-3 Sylvester determinant; no pivot or leading degree lost."""
    a,d=coefficients(A)
    b,e=coefficients(B)
    assert len(a)==len(b)==4
    rows=[([[]]*j)+list(reversed(r))+([[]]*(2-j)) for r in (a,b) for j in range(3)]
    states={0:[1]}
    for i in range(6):
        out={}
        for mask,v in states.items():
            for j,k in enumerate(rows[i]):
                if k and not (mask>>j)&1:
                    m=mask|(1<<j)
                    s=-1 if (mask>>(j+1)).bit_count()%2 else 1
                    out[m]=add(out.get(m,[]),scale(mul(v,k),s))
        states=out
    p=mul(d,e)
    rr=RatX(states.get(63,[]),mul(p,mul(p,p)))
    return rr.n

def main():
    nodes,J,K,_,_,_,ds,hull=data(RatX((0,1)))
    want=[(1,), (0,0,0,0,1,4,6,4,1),None]
    r0=mul((-5,2),GOLD)
    want[2]=mul(mul(r0,mul(r0,r0)),[1,4,6,4,1])
    for j,w in zip((0,2,3),want):
        assert gcd(evaluate(J,nodes[j]).n,evaluate(K,nodes[j]).n)==monic(list(w))
    A=resultant(ds[0],ds[1]); B=resultant(ds[0],ds[2])
    assert len(A)==75 and len(B)==105
    h=[1]
    for f,k in (((-1,1),1),((-5,2),1),((0,1),4),((1,1),6),
                (GOLD,1),(C3,2),(F3,1),(F4,1),(F25,1)):
        for _ in range(k):
            h=mul(h,f)
    assert gcd(A,B)==monic(h)
    rows=[]
    for cf in (F3,F4,F25):
        f=list(map(F,cf))
        _,J,K,a2,a3,rB,d,H=data(QMod(f,(0,1)))
        g=gcd(gcd(d[0],d[1]),d[2])
        z=gcd(g,H)
        p=exact(g,z)
        rows.append((len(cf)-1,len(g)-1,len(z)-1,len(p)-1))
        if len(cf)==26:
            assert len(p)==2
            s=-p[0]/p[1]
            assert evaluate(H,s)
            assert not evaluate(a2,s) and not evaluate(J,s)
            assert evaluate(a3,s) and evaluate(K,s) and rB[0]
    report(rows)

if __name__=="__main__":
    main()
