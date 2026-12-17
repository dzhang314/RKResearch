#!/usr/bin/env python3
"""Shared five-row obstructions for real width-15 SDIRK10 at five Gauss labels."""
from fractions import Fraction
from math import isqrt
from sys import argv

assert __debug__
P=(-1,30,-210,560,-630,252)

def ev(f,x):
    return sum(a*x**j for j,a in enumerate(f))

for l,r in ((46,47),(230,231)):
    assert ev(P,Fraction(l,1000))*ev(P,Fraction(r,1000))<0

p=211
nodes=(55,82,106,130,157)
q=lambda a:a%p
inv=lambda a:pow(a%p,-1,p)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))%p
trans=lambda A:list(map(list,zip(*A)))
half=inv(2)
def place(prime,mesh):
    global p,nodes,half
    p,nodes=prime,mesh
    assert p>5 and all(p%d for d in range(2,isqrt(p)+1))
    half=inv(2)
    assert P[-1]%p and half in nodes and len(set(nodes))==5
    assert all(a and q(1-a) in nodes and ev(P,a)%p==0 for a in nodes)
    assert all(ev([j*a for j,a in enumerate(P) if j],x)%p for x in nodes)

def solve(A,b):
    R=[[q(x) for x in row]+[q(z)] for row,z in zip(A,b)]
    n=len(R)
    assert len(b)==n and all(len(w)==n+1 for w in R)
    for k in range(n):
        j=next(j for j in range(k,n) if R[j][k])
        R[j],R[k]=R[k],R[j]
        tt=inv(R[k][k])
        R[k]=[q(tt*a) for a in R[k]]
        for j in range(n):
            if j!=k:
                R[j]=[q(b-R[j][k]*a) for a,b in zip(R[k],R[j])]
    return [r[-1] for r in R]

def det(A):
    M=[row[:] for row in A]
    u=1
    for k in range(len(M)):
        j=next((i for i in range(k,len(M)) if M[i][k]),-1)
        if j==-1:
            return 0
        if j!=k:
            u=-u
            M[j],M[k]=M[k],M[j]
        u=q(u*M[k][k])
        d=inv(M[k][k])
        for j in range(k+1,len(M)):
            t=q(M[j][k]*d)
            M[j]=[q(b-t*a) for a,b in zip(M[k],M[j])]
    return q(u)

def syl(f,g):
    a,b=len(f)-1,len(g)-1
    assert f[-1] and g[-1]
    return det([[0]*i+w+[0]*(d-1-i) for w,d in ((f,b),(g,a)) for i in range(d)])

def deflate(f,a):
    # Exact monic factor checked in the residue as well as proved analytically.
    assert len(f)==3 and q(ev(f,a))==0
    return [q(f[1]+a*f[2]),f[2]]

def three_frame(clocks,arithmetic):
    ga=clocks[0]
    assert ga and len(set(clocks))==3
    _,y,z=[q(c*inv(ga)) for c in clocks]
    u=q(y-1)
    kap=q(1+2*u-u*u)
    H=q(-2+u+4*u*u-u**3)
    assert kap and (not arithmetic or H)
    assert z==q(2*y-1 if arithmetic else 4-y)
    a=q((3*u-2)*inv(H)) if arithmetic else 0
    t=q(2*u*a)
    G=[q(-1+a*(1+u)),q(2-a*(2+u)),q(-half+a)]
    mu=[q(a-b) for a,b in zip([0]+[q(g*inv(j+1))for j,g in enumerate(G)],G+[0])]
    v3=[1,y,z]
    g3=[q(ev(G,x))for x in v3]
    assert u and kap and all(g3)
    assert len(set(v3))==3 and g3[:2]==[half,kap*half%p]
    L3=[[1,0,0,0],[u,1,0,0],[q(z-1-t),t,1,0]]
    xx=[q(x*inv(ga))for x in nodes]
    def h(x):
        return q(1+(x-1)*inv(kap))
    def d(x):
        return q(2*inv(3)*(x+h(x)))
    return ga,v3,g3,G,mu,L3,xx,h,d

def fourth_frames(clocks,arithmetic):
    ga,v3,g3,G,mu,L3,xx,h,d=three_frame(clocks,arithmetic)
    assert all(q(ev(mu,x)) for x in xx)
    for v in xx:
        B=q(h(v)-(G[1]+1)-G[2]*d(v))
        assert B
        gv=q(ev(mu,v)*inv(B))
        assert gv
        if v in v3:
            assert gv==g3[v3.index(v)]
            continue
        strict=solve([[x**k for x in v3]for k in range(3)],
                     [v-1, v*v*half-v+gv, v**3*inv(3)-v*v+d(v)*gv])
        L4=L3+[strict+[1]]
        x4=v3+[v]
        g4=g3+[gv]
        assert all(dot(r,[1]*4)==x for r,x in zip(L4,x4))
        assert all(q(dot(r,x4)-x*x*half)==g for r,x,g in zip(L4,x4,g4))
        assert all(dot(r,g4)==q(h(x)*g) for r,x,g in zip(L4,x4,g4))
        x2=[q(x*x) for x in x4]
        assert all(q(dot(r,x2)-x**3*inv(3))==q(d(x)*g) for r,x,g in zip(L4,x4,g4))
        x3=[q(x**3) for x in x4]
        xg=[q(x*g) for x,g in zip(x4,g4)]
        V=[[1,x,x*x%p,g] for x,g in zip(x4,g4)]
        assert det(V)
        yield (ga,v,L4,x4,g4,x3,xg,V,h,d,xx)

def fifth_rows(clocks,arithmetic):
    output=[]
    for ga,v,L4,x4,g4,x3,xg,V,h,d,xx in fourth_frames(clocks,arithmetic):
        e=solve(V,[q((dot(r,x3)-x**4*inv(4))*inv(g)) for r,x,g in zip(L4,x4,g4)])
        f=solve(V,[q(dot(r,xg)*inv(g)) for r,g in zip(L4,g4)])
        vals=[]
        for w in xx:
            A=solve(trans(V),[w-1,w*w*half-w,w**3*inv(3)-w*w,0])
            D=solve(trans(V),[0,1,d(w),h(w)-1])
            r0=[q(dot(A,x3)+w**3-w**4*inv(4)),
                q(dot(D,x3)-ev(e[:3],w)),q(-e[3])]
            r1=[dot(A,xg),q(w+dot(D,xg)-ev(f[:3],w)),q(-f[3])]
            assert r0[2] and r1[2]
            if w in x4:
                g=g4[x4.index(w)]
                r0,r1=deflate(r0,g),deflate(r1,g)
            r=syl(r0,r1)
            assert r
            vals.append(r)
        output.append((ga,v,vals))

    return output

def five_gauss():
    place(211,(55,82,106,130,157))
    rows=[]
    for ga in nodes:
        if ga!=half:
            rows.extend(fifth_rows((ga,half,q(1-ga)),True))
    assert rows==[
        (55,13,[52,196,75,158,42]), (55,175,[118,124,98,128,2]),
        (82,65,[5,162,35,206,37]), (82,128,[181,136,126,51,184]),
        (130,41,[132,78,128,22,205]), (130,71,[19,101,37,85,141]),
        (157,61,[58,95,128,59,134]), (157,107,[190,152,133,120,21]),
    ]
    print("Width15 five-Gauss: 8 actual forward prefix frames, 40 padded fifth-row determinants")
    print("Gauss roots at p211:", nodes, "; forward prefix/resultant table:", rows)

def early_outsider():
    place(1579,(403,772,790,808,1177))
    counts=[]
    products=[]
    for arithmetic in (False,True):
        for missing in range(3):
            frames=candidates=0
            product=1
            for a in nodes:
                for b in nodes:
                    if a==b:
                        continue
                    # The only three-Gauss arithmetic progression has
                    # midpoint 1/2 and reflected endpoints.
                    if arithmetic:
                        if ((missing==0 and a==half) or
                            (missing==1 and q(a+b)==1) or
                            (missing==2 and b==half)):
                            continue
                    data=iter((a,b))
                    clocks=[next(data) if i!=missing else None for i in range(3)]
                    if arithmetic:
                        x=(2*a-b,(a+b)*half,2*b-a)[missing]
                    else:
                        x=((a+b)*inv(4),4*a-b,4*a-b)[missing]
                    clocks[missing]=q(x)
                    assert clocks[missing] not in nodes and clocks[0]
                    frames+=1
                    lifted=fifth_rows(clocks,arithmetic)
                    assert len(lifted)==3
                    for _,_,r in lifted:
                        assert len(r)==5
                        candidates+=len(r)
                        for item in r:
                            product=q(product*item)
            assert (frames,candidates)==((16,240) if arithmetic else (20,300))
            counts.append((frames,candidates))
            products.append(product)
    assert sum(i for i,j in counts)==108 and sum(j for i,j in counts)==1620
    print("Width15 one early non-Gauss: 108 actual forward triples, 1620 padded fifth-row determinants")
    print("Gauss roots at p1579:",nodes,"; zero-tap/AP counts and products:",counts,products)

def late_outsider_guards():
    place(211,(55,82,106,130,157))

    def sub(a,b):
        n=max(len(a),len(b))
        c=[q(x-y) for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))]
        while c and not c[-1]:
            c.pop()
        return c

    def scale(a,t):
        return [q(c*t) for c in a]

    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]=q(c[i+j]+x*y)
        return c

    def mu(a):
        return sub([0]+[q(c*inv(i+1)) for i,c in enumerate(a)],a)

    def norm(f,m):
        k=len(m)-1
        assert k>0 and m[-1]
        def red(g):
            r=g+[]
            for i in range(len(r)-1,k-1,-1):
                lead=q(r[i]*inv(m[k]))
                for j in range(k):
                    r[i-k+j]=q(r[i-k+j]-lead*m[j])
                r[i]=0
            return (r+[0]*k)[:k]
        return det(trans([red([0]*i+f) for i in range(k)]))

    def prod_nonzero(items,n):
        assert len(items)==n and all(items)
        ans=1
        for r in items:
            ans=q(ans*r)
        return ans

    products=[]
    affine_products=[]
    clean_products=[]
    for ga in nodes:
        if ga==half:
            continue
        _,x,g,U,m,L3,xx,h,d=three_frame((ga,half,q(1-ga)),True)
        assert len(m)==4 and m[-1] and all(q(ev(m,z)) for z in x)
        vec3=[q(z**3) for z in x]
        vecg=[q(z*b) for z,b in zip(x,g)]
        V=[[1,z,q(z*z)] for z in x]
        pe=solve(V,[q((dot(row,vec3)-z**4*inv(4))*inv(b)) for row,z,b in zip(L3,x,g)])
        pf=solve(V,[q(dot(row,vecg)*inv(b)) for row,b in zip(L3,g)])
        B=sub(sub([h(0),q(h(1)-h(0))],[q(1+U[1])]),
              scale([d(0),q(d(1)-d(0))],U[2]))
        assert len(B)>0 and all(q(ev(B,z)) for z in x)
        T3=[1]
        for z in x:
            T3=mul(T3,[-z,1])
        S=sub(m,mul(B,U))
        assert len(S)==4
        eta=S[3]
        assert eta and S==scale(T3,eta)
        pol_e=sub([0,0,0,1],T3)
        pol_f=sub([0]+U,scale(T3,U[2]))
        e4=scale(mu(T3),-1)
        f4=mu(pol_f)
        def fifth_affines(w,a):
            moments=[q(w-1),q(w*w*half-w+a),q(w**3*inv(3)-w*w+d(w)*a)]
            lam=q((h(w)-1)*a-dot(U,moments))
            A=sub([q(w**3-w**4*inv(4)+dot(pol_e,moments)-a*ev(pe,w))],
                  scale(B,-lam*inv(eta)))
            C=sub([q(w*a+dot(pol_f,moments)-a*ev(pf,w)),lam],
                  scale(B,-U[2]*lam*inv(eta)))
            return A,C

        values=[]
        affine_tests=[]
        for w in xx:
            A0,C0=fifth_affines(w,0)
            ar,cr=A0,C0
            if w in x:
                A1plusA0,C1plusC0=fifth_affines(w,1)
                ar,cr=sub(A1plusA0,A0),sub(C1plusC0,C0)
            affine_tests.append(det([(p0+[0,0])[:2] for p0 in (ar,cr)]))
            for a in [0]+([q(ev(U,w))] if w not in x else []):
                A,C=fifth_affines(w,a)
                P=sub(mul(e4,C),mul(f4,A))
                assert len(P)<=6
                values.append(norm(P,m))
        products.append(prod_nonzero(values,7))
        affine_products.append(prod_nonzero(affine_tests,5))

        for _,_,_,_,_,x3,xg,V4,_,_,_ in fourth_frames((ga,half,q(1-ga)),True):
            e=solve(V4,x3)
            f=solve(V4,xg)
            clean_e=[q(-e[0]),q(e[0]-e[1]),q(e[1]*half-e[2]),q(1+e[2]*inv(3)),q(-inv(4))]
            clean_f=[q(-f[0]),q(f[0]-f[1]),q(f[1]*half-f[2]),q(f[2]*inv(3))]
            clean_products.append(norm(clean_f,clean_e))

    assert len(products)==len(affine_products)==4
    assert len(clean_products)==8 and all(clean_products)
    print("Width15 late outsider: 28 zero-fourth cubic norms",products)
    print("Width15 late outsider: 20 affine guards and 8 zero-fifth quartic norms",
          affine_products,clean_products)

if "--late-outsider-guards" in argv[1:]:
    late_outsider_guards()
elif "--early-outsider" in argv[1:]:
    early_outsider()
else:
    five_gauss()
