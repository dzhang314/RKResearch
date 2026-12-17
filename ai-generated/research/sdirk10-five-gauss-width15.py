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

def fourth_frames(clocks,arithmetic,fourth_mesh=None):
    ga,v3,g3,G,mu,L3,xx,h,d=three_frame(clocks,arithmetic)
    assert all(q(ev(mu,x)) for x in xx)
    for v in xx if fourth_mesh is None else fourth_mesh:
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

def defect_fits(V,L4,x4,g4,x3,xg):
    e=solve(V,[q((dot(r,x3)-x**4*inv(4))*inv(g)) for r,x,g in zip(L4,x4,g4)])
    f=solve(V,[q(dot(r,xg)*inv(g)) for r,g in zip(L4,g4)])
    return e,f

def fifth_rows(clocks,arithmetic,fifth_mesh=None,fourth_mesh=None):
    output=[]
    for ga,v,L4,x4,g4,x3,xg,V,h,d,xx in fourth_frames(clocks,arithmetic,fourth_mesh):
        e,f=defect_fits(V,L4,x4,g4,x3,xg)
        vals=[]
        for w in xx if fifth_mesh is None else fifth_mesh:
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

def early_frames(arithmetic,missing):
    for a in nodes:
        for b in nodes:
            if a==b:
                continue
            # The only three-Gauss progression has the center and reflected endpoints.
            if arithmetic and ((missing==0 and a==half) or
                               (missing==1 and q(a+b)==1) or
                               (missing==2 and b==half)):
                continue
            pair=iter((a,b))
            clocks=[next(pair) if i!=missing else None for i in range(3)]
            x=((2*a-b,(a+b)*half,2*b-a) if arithmetic
               else ((a+b)*inv(4),4*a-b,4*a-b))[missing]
            clocks[missing]=q(x)
            assert clocks[missing] not in nodes and clocks[0]
            yield clocks

def early_outsider():
    place(1579,(403,772,790,808,1177))
    counts=[]
    products=[]
    for arithmetic in (False,True):
        for missing in range(3):
            frames=candidates=0
            product=1
            for clocks in early_frames(arithmetic,missing):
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

def late_model(ga):
    return forward_model((ga,half,q(1-ga)),True)

def forward_model(clocks,arithmetic):
    _,x,g,U,m,L3,xx,h,d=three_frame(clocks,arithmetic)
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

    return x,U,m,xx,h,d,B,T3,eta,pe,pf,pol_e,pol_f,e4,f4,fifth_affines

def clean_pair(e,f):
    return ([q(-e[0]),q(e[0]-e[1]),q(e[1]*half-e[2]),q(1+e[2]*inv(3)),q(-inv(4))],
            [q(-f[0]),q(f[0]-f[1]),q(f[1]*half-f[2]),q(f[2]*inv(3))])

def late_outsider_guards():
    place(211,(55,82,106,130,157))
    products=[]
    affine_products=[]
    clean_products=[]
    for ga in nodes:
        if ga==half:
            continue
        x,U,m,xx,h,d,B,T3,eta,pe,pf,pol_e,pol_f,e4,f4,fifth_affines=late_model(ga)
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
            clean_e,clean_f=clean_pair(e,f)
            clean_products.append(norm(clean_f,clean_e))

    assert len(products)==len(affine_products)==4
    assert len(clean_products)==8 and all(clean_products)
    print("Width15 late outsider: 28 zero-fourth cubic norms",products)
    print("Width15 late outsider: 20 affine guards and 8 zero-fifth quartic norms",
          affine_products,clean_products)

def add(a,b):
    return sub(a,scale(b,-1))

def divrem(a,b):
    r=add(a,[])
    Q=[0]*max(0,len(r)-len(b)+1)
    while len(r)>=len(b):
        k=len(r)-len(b)
        t=q(r[-1]*inv(b[-1]))
        Q[k]=t
        r=sub(r,[0]*k+scale(b,t))
    return Q,r

def compose(f,x):
    a=[]
    for c in reversed(f):
        a=add(mul(a,x),[c])
    return a

def fourth_residue_data(data):
    _,_,m,_,_,d,B,T,eta,pe,pf,pol_e,pol_f,e4,f4,_=data
    dpoly=[d(0),q(d(1)-d(0))]
    Ac=add([pol_e[1]],scale(dpoly,pol_e[2]))
    Bc=add([pol_f[1],1],scale(dpoly,pol_f[2]))
    en=add(mul(B,e4),mul(m,Ac))
    fn=add(mul(B,f4),mul(m,Bc))
    e,rem_e=divrem(sub(en,mul(m,pe)),scale(T,eta))
    f,rem_f=divrem(sub(fn,mul(m,pf)),scale(T,eta))
    assert not rem_e and not rem_f and len(e)<=3 and len(f)<=3
    return Ac,Bc,e,f

def fourth_outside_models(ga):
    data=late_model(ga)
    x,U,m,xx,_,_,B,T,eta,_,_,_,_,_,_,affine=data
    _,_,e,f=fourth_residue_data(data)
    for w in xx:
        A0,C0=affine(w,0)
        A10,C10=affine(w,1)
        A1,C1=sub(A10,A0),sub(C10,C0)
        L0,L1=sub(mul(f,A0),mul(e,C0)),sub(mul(f,A1),mul(e,C1))
        if w in x:
            Q=L1
            an,ad=mul(m,A1),mul(B,e)
            guards=[m,sub(an,scale(ad,ev(U,w)))]
            degree=3
        else:
            D=sub(mul(A0,C1),mul(A1,C0))
            assert len(D)<=2
            R=add(mul(mul(m,D),L1),mul(mul(B,L0),add(L0,scale(L1,ev(U,w)))))
            Q,rem=divrem(R,[-w,1])
            assert not rem
            an,ad=scale(L0,-1),L1
            guards=[m]
            degree=6
        yield degree,Q,U,T,[0,1],[w],scale(T,eta),B,an,ad,guards

def fifth_outside_models(ga):
    _,U,_,_,h,d,_,T,_,*_=late_model(ga)
    hh=[q(h(0)-1),q(h(1)-h(0))]
    dd=[d(0),q(d(1)-d(0))]
    def linear(R):
        return add([R[1]],add(scale(dd,R[2]),scale(hh,R[3])))

    for _,v,L4,x4,g4,x3,xg,V,_,_,_ in fourth_frames((ga,half,q(1-ga)),True):
        e,f=defect_fits(V,L4,x4,g4,x3,xg)
        R,S=solve(V,x3),solve(V,xg)
        A0,B0=clean_pair(R,S)
        A1,B1=sub(linear(R),e[:3]),sub(add(linear(S),[0,1]),f[:3])
        assert e[3] and f[3]
        L0=sub(scale(B0,-e[3]),scale(A0,-f[3]))
        L1=sub(scale(B1,-e[3]),scale(A1,-f[3]))
        Q=sub(mul(L0,L0),mul(L1,sub(mul(A1,B0),mul(A0,B1))))
        for z in x4:
            Q,rem=divrem(Q,[-z,1])
            assert not rem
        n4=[q(g4[-1]-ev(U,v))]
        assert n4[0]
        yield 4,Q,U,T,[v],[0,1],n4,[1],scale(L0,-1),L1,[]

def monic_graph(model,mesh):
    degree,Q,U,T,v,w,n4,d4,an,ad,guards=model
    assert len(Q)==degree+1 and Q[-1]
    Q=scale(Q,inv(Q[-1]))
    checks=[n4,d4,an,ad,mesh,[q(j*c) for j,c in enumerate(Q) if j]]+guards
    unit=prod_nonzero([norm(P0,Q) for P0 in checks],len(checks))
    return Q,unit

def null_model(model):
    _,_,U,T,v,w,n4,d4,an,ad,_=model
    # Clear the two prefix graph denominators in the grade-three null model.
    n5=sub(an,mul(ad,compose(U,w)))
    s5=mul(sub(w,v),n5)
    r5=sub(mul(mul(n4,ad),compose(T,w)),mul(mul(compose(T,v),d4),n5))
    tpart=mul(s5,n4)
    upart=sub(mul(mul(d4,s5),compose(T,v)),mul(r5,v))
    return [add(add(scale(tpart,T[j]),scale(upart,(U+[0])[j])),
                scale(r5,([0]+U)[j])) for j in range(4)]

def probe_at(p3,z,shift):
    out=[]
    for j,c in enumerate(p3):
        k=j+shift
        out=add(out,scale(c,q(z**(k+1)*inv(k+1)-z**k)))
    return out

def unique_outsider():
    place(2617,(41,1098,1309,1520,2577))
    counts={3:0,4:0,6:0}
    products={i:[1,1,1] for i in counts}
    for ga in nodes:
        if ga==half:
            continue
        gauss=[q(z*inv(ga)) for z in nodes]
        mesh=[q(c*ga**j) for j,c in enumerate(P)]
        for models in (fourth_outside_models(ga),fifth_outside_models(ga)):
            for model in models:
                degree=model[0]
                Q,unit=monic_graph(model,mesh)
                products[degree][0]=q(products[degree][0]*unit)
                p3=null_model(model)
                for y in gauss:
                    F,G=probe_at(p3,y,0),probe_at(p3,y,1)
                    n=norm(F,Q)
                    assert n
                    products[degree][1]=q(products[degree][1]*n)
                    cuts=[norm(sub(G,scale(F,z)),Q) for z in gauss]
                    products[degree][2]=q(products[degree][2]*prod_nonzero(cuts,5))
                counts[degree]+=1
    assert counts=={3:12,4:8,6:8}
    print("Width15 unique outsider at p2617: prefix degrees/counts",counts)
    print("Monic/pivot guards, clean6, clean7 (140/700 probes):",products)

def common_reflected_outsider():
    place(2617,(41,1098,1309,1520,2577))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        polynomials=[]
        for modes in (fourth_outside_models(ga),fifth_outside_models(ga)):
            for degree,Q,*_ in modes:
                assert len(Q)==degree+1 and Q[-1]
                polynomials.append(scale(Q,inv(Q[-1])))
        assert sorted(len(Q)-1 for Q in polynomials)==[3,3,3,4,4,6,6]
        mirror=[compose(Q,[inv(ga),-1]) for Q in polynomials]
        assert all(len(R)==len(Q) and R[-1]==q((-1)**(len(Q)-1))
                   for R,Q in zip(mirror,polynomials))
        vals=[norm(R,Q) for i,Q in enumerate(polynomials) for R in mirror[i:]]
        receipt.append(prod_nonzero(vals,28))
    assert len(receipt)==4
    print("Width15 common reflected outsider: 112 monic clock comparisons at p2617",receipt)

def early_same_outsider():
    place(1579,(403,772,790,808,1177))
    receipt=[]
    for arithmetic in (False,True):
        for missing in range(3):
            fourth,fifth=[],[]
            for clocks in early_frames(arithmetic,missing):
                _,x,_,U,_,_,_,h,d=three_frame(clocks,arithmetic)
                z=x[missing]
                fourth.append(q(h(z)-1-U[1]-U[2]*d(z)))
                for _,_,r in fifth_rows(clocks,arithmetic,(z,)):
                    assert len(r)==1
                    fifth.extend(r)
            n=16 if arithmetic else 20
            receipt.append((prod_nonzero(fourth,n),prod_nonzero(fifth,3*n)))
    print("Width15 clean same clock: early-repeat products (108/324)",receipt)

def polynomial_probe(p3,z,shift):
    out=[]
    for j,c in enumerate(p3):
        k=j+shift
        out=add(out,mul(c,[0]*k+[q(-1),inv(k+1)]))
    return compose(out,z)

def reflected_fourth_raw_polynomial(ga,U):
    u=q(half*inv(ga)-1)
    kap=q(1+2*u-u*u)
    y=[inv(ga),q(-1)]
    return add(scale(sub(y,[q(1+kap*U[1])]),q(U[2]-3*half)),
               scale(add(y,[q(1+U[1])]),q(kap*U[2])))

def repeated_late_probes(on_graph=None):
    place(2617,(41,1098,1309,1520,2577))
    counts={3:0,4:0,6:0}
    receipt={i:[1,1,1,1] for i in counts}
    v=[0,1]
    for ga in nodes:
        if ga==half:
            continue
        gauss=[q(z*inv(ga)) for z in nodes]
        mesh=[q(c*ga**j) for j,c in enumerate(P)]
        # Legacy reflected fourth raw determinant at the actual outside value.
        _,_,_,U,m,_,_,_,_=three_frame((ga,half,q(1-ga)),True)
        delta=reflected_fourth_raw_polynomial(ga,U)
        for models in (fourth_outside_models(ga),fifth_outside_models(ga)):
            for model in models:
                degree=model[0]
                Q,_=monic_graph(model,mesh)
                p3=null_model(model)
                Fv,Gv=polynomial_probe(p3,v,0),polynomial_probe(p3,v,1)
                cuts=[[norm(delta,Q)],[norm(Fv,Q)],[],[]]
                for y in gauss:
                    F,G=probe_at(p3,y,0),probe_at(p3,y,1)
                    cuts[2].append(norm(sub(G,mul(v,F)),Q))
                    cuts[3].append(norm(sub(Gv,scale(Fv,y)),Q))
                for j,n in enumerate((1,1,5,5)):
                    receipt[degree][j]=q(receipt[degree][j]*prod_nonzero(cuts[j],n))
                counts[degree]+=1
                if on_graph is not None:
                    on_graph(ga,m,Q)
    assert counts=={3:12,4:8,6:8}
    if on_graph is None:
        print("Width15 clean same clock: late repeat raw/zero6/mixed7 products",receipt)

def slot45_degree_identity():
    # After clearing 3 H kappa D, the leading relationship is degree at most 8.
    for u in range(9):
        H=-2+u+4*u*u-u**3
        k=1+2*u-u*u
        W=(u-2)*(u-1)**2
        D=4*u**3-12*u*u+3*u+2
        P0=4*u**5-20*u**4+19*u**3+24*u*u-9*u-6
        B0=3*H-W*(k+1)
        assert B0*D-W*P0+(3*H*k+B0)*(3*u-2)==0

def slot45_repeat_graph(data):
    _,U,m,_,_,_,B,T,eta,pe,pf,_,_,_,_,_=data
    Ac,Bc,e,f=fourth_residue_data(data)
    D=scale(mul(B,B),inv(eta))
    Te=sub(add(Ac,D),pe)
    Tf=sub(add(add(Bc,mul([0,1],B)),scale(D,U[2])),pf)
    C=sub(mul(f,Te),mul(e,Tf))
    assert len(C)<=4 and len(B)==2
    Q,rem=divrem(C,B)
    assert not rem and len(Q)==3 and Q[-1]
    Q=scale(Q,inv(Q[-1]))
    an=sub(mul(m,Te),mul(e,scale(T,eta)))
    return Q,an,e,Te,Tf


def double_single_beta_early_alpha_repeat():
    slot45_degree_identity()
    place(1579,(403,772,790,808,1177))
    cuts=[[],[],[]]
    for slot in (1,2):
        count=0
        for frame in early_frames(True,slot):
            if frame[0]==half:
                continue
            count+=1
            data=forward_model(frame,True)
            _,U,m,gs,*_=data
            Q,an,_,_,_=slot45_repeat_graph(data)
            R=mu([0]+U)
            cuts[0].append(norm(m,Q))
            cuts[1].append(norm(an,Q))
            cuts[2].extend(norm([ev(R,t),q(-ev(m,t))],Q) for t in gs)
        assert count==12
    print("Width15 double/single beta old third bank, alpha repeated rows 4/5: p1579")
    print("24 clean-fourth, 24 clean-fifth and 120 first strict norms:",
          tuple(prod_nonzero(z,n) for z,n in zip(cuts,(24,24,120))))


def slot45_same_outsider(on_graph=None):
    slot45_degree_identity()
    place(2617,(41,1098,1309,1520,2577))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        x,U,m,gauss,_,_,B,T,eta,pe,pf,_,_,e4,f4,_=data
        Q,an,e,Te,Tf=slot45_repeat_graph(data)
        exc=norm(sub(mul(e4,Tf),mul(f4,Te)),m)
        mesh=[q(c*ga**j) for j,c in enumerate(P)]
        guards=[m,B,e,an,T,mesh,[Q[1],q(2*Q[2])]]
        # The true null model is (X-v)U(X); no fifth graph division is used.
        p3=[sub([([0]+U)[j]],scale([0,1],(U+[0])[j])) for j in range(4)]
        row6=[]
        row7=[]
        for w in gauss:
            F,G=probe_at(p3,w,0),probe_at(p3,w,1)
            row6.append(norm(F,Q))
            row7.extend(norm(sub(G,scale(F,t)),Q) for t in gauss)
        assert exc
        receipt.append((exc,prod_nonzero([norm(A,Q) for A in guards],len(guards)),
                        prod_nonzero(row6,5),prod_nonzero(row7,25)))
        if on_graph is not None:
            on_graph(ga,U,Q)
    assert len(receipt)==4
    if on_graph is None:
        print("Width15 clean same clock: slots4/5 exceptional/graph/zero6/zero7 products",receipt)

def clean_same_outsider():
    early_same_outsider()
    repeated_late_probes()
    slot45_same_outsider()

def twice_probe(p3,y):
    E=[]
    for j,c in enumerate(p3):
        mu2=q(y**(j+2)*inv(j+1)*inv(j+2)-2*y**(j+1)*inv(j+1)+y**j)
        E=add(E,scale(c,mu2))
    return E

def twice_strict_clean_window():
    place(2617,(41,1098,1309,1520,2577))
    counts={3:0,4:0,6:0}
    products={d:1 for d in counts}
    for ga in nodes:
        if ga==half:
            continue
        gauss=[q(z*inv(ga)) for z in nodes]
        mesh=[q(c*ga**j) for j,c in enumerate(P)]
        for models in (fourth_outside_models(ga),fifth_outside_models(ga)):
            for model in models:
                degree=model[0]
                Q,_=monic_graph(model,mesh)
                p3=null_model(model)
                cuts=[]
                for y in gauss:
                    cuts.append(norm(twice_probe(p3,y),Q))
                products[degree]=q(products[degree]*prod_nonzero(cuts,5))
                counts[degree]+=1
    assert counts=={3:12,4:8,6:8}
    print("Width15 twice-strict clean window: 140 monic Gaussian probes at p2617",products)

def star_fifth_identities():
    # Exact interpolation of the numerator identities: after multiplying by k,
    # their degree is at most three in k and at most five in y.
    def exact_mu(poly,y):
        return sum(Fraction(c)*(Fraction(y**(j+1),j+1)-y**j)
                   for j,c in enumerate(poly))

    for k in range(1,5):
        T=[-k-2,k+6,-5,1]
        Sf=[Fraction(-k-2,2),Fraction(k+4,2),Fraction(-1,2)]
        e2,f2=Fraction(1-2*k,2),Fraction(k,2)
        for y in range(6):
            B=Fraction(4*(y-1)+k*(y-5),3*k)
            D=Fraction(2,3)*(y+1+Fraction(y-1,k))
            m=exact_mu([-1,2,Fraction(-1,2)],y)
            e0,f0=-exact_mu(T,y),exact_mu(Sf,y)
            Pe=1-Fraction(2*y,k)+(Fraction(1,2)+Fraction(2,k))*y*y
            Pf=y+Fraction(y-1,k)
            Ce=-k-6+5*D-Pe
            Cf=y+Fraction(k+4,2)-D/2-Pf
            scaleT=Fraction(2,3*k)*ev(T,y)
            assert B*e0+m*Ce==scaleT*e2 and B*f0+m*Cf==scaleT*f2
            beta=Fraction(2+k-3*k*y,4)
            assert f2*e0-e2*f0==-beta*m and f2*Ce-e2*Cf==beta*B

def star_two_early_outsiders():
    star_fifth_identities()
    place(211,(55,82,106,130,157))
    U=[q(-1),2,q(-half)]
    m=mu(U)
    def cubic(y):
        return y**3-9*y**2+18*y-6
    counts=0
    receipt=[]
    for ga in nodes:
        gauss=[q(z*inv(ga)) for z in nodes]
        unit_leads,unit_graph,first,second=[],[],[],[]
        for v in gauss:
            if v==1:
                continue
            for w in gauss:
                if w in (1,v):
                    continue
                R=q(3*v-2*w-1)
                A=q(cubic(v)*(w-5)-cubic(w)*(v-5))
                B0=q(4*(cubic(v)*(w-1)-cubic(w)*(v-1)))
                assert R and A
                k=q(-B0*inv(A))
                bv=q(4*(v-1)+k*(v-5))
                bw=q(4*(w-1)+k*(w-5))
                T=[q(-k-2),q(k+6),q(-5),1]
                mv,mw=q(ev(m,v)),q(ev(m,w))
                units=q(k*bv*bw*ev(T,v)*mv*mw)
                assert units
                gv,gw=q(3*k*mv*inv(bv)),q(3*k*mw*inv(bw))
                p3=[ev(c,0) for c in null_model(
                    (None,None,U,T,[v],[w],[q(gv-ev(U,v))],[1],[gw],[1],[]))]
                F=mu(p3)
                G=mu(F)
                unit_leads.append(q(R*A))
                unit_graph.append(units)
                first.extend(q(ev(F,t)) for t in gauss)
                second.extend(q(ev(G,t)) for t in gauss)
                counts+=1
        receipt.append(tuple(prod_nonzero(a,n) for a,n in
                            ((unit_leads,12),(unit_graph,12),(first,60),(second,60))))
    assert counts==60 and len(receipt)==5
    print("Width15 two early distinct outsiders, star: 60 Gauss roles, 300/300 probes",receipt)


def double_single_both_early_star_repeat():
    star_fifth_identities()
    place(211,(55,82,106,130,157))
    R=[q(-6),18,q(-9),1]
    U=[q(-1),2,q(-half)]
    m,mu_XU=mu(U),mu([0]+U)
    mu_m=mu(m)
    k=[q(-2),4,q(-1)]  # k=4a-2-a^2 at the repeated outside clock a.
    T=[sub(scale(k,-1),[2]),add(k,[6]),[q(-5)],[1]]
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(z*inv(ga)) for z in nodes]
        cubic,clean,fixed=[],[],[]
        for s in gs:
            obs=sub([q(ev(mu_XU,s))],scale([0,1],ev(m,s)))
            cubic.append(norm(add(mul(add(k,[4]),obs),scale(probe_at(T,s,0),2)),R))
        for v in gs:
            if v==1:
                continue
            w=q((3*v-1)*half)
            kw=q(4*w-2-w*w)
            Tw=[q(-kw-2),q(kw+6),q(-5),1]
            bv=q((4*(v-1)+kw*(v-5))*half)
            clean.append(q(ev(mu_m,w)))
            H=mu(Tw)
            fixed.extend(q((w-v)*ev(H,s)+bv*(w*ev(m,s)-ev(mu_XU,s))) for s in gs)
        receipt.append(tuple(prod_nonzero(xs,n)
                             for xs,n in ((cubic,5),(clean,4),(fixed,20))))
    assert len(receipt)==4
    print("Width15 both early labels and a third early outsider: nonzero-kappa STAR p211")
    print("20 shared cubic, 16 fixed clean and 80 fixed first-strict guards:",receipt)


def star_mixed_models(ga,r):
    # r is the other Gaussian clock among the first three; their remaining clock is 4-r.
    gs=[q(z*inv(ga)) for z in nodes]
    outside=q(4-r)
    k=q(4*r-2-r*r)
    assert k and outside not in gs
    U=[q(-1),2,q(-half)]
    T=[q(-k-2),q(k+6),q(-5),1]
    R=[q(-6),18,q(-9),1]
    Bn=[q(-4-5*k),q(4+k)]
    B=scale(Bn,inv(3*k))
    m=mu(U)
    eta=q(2*inv(3*k))
    e0=scale(mu(T),-1)
    f0=mu([q(-half*(k+2)),q(half*(k+4)),q(-half)])
    D=[q(2*inv(3)*(1-inv(k))),q(2*inv(3)*(1+inv(k)))]
    Pe=[1,q(-2*inv(k)),q(half+2*inv(k))]
    Pf=[q(-inv(k)),q(1+inv(k))]
    Ce=sub(add([q(-k-6)],scale(D,5)),Pe)
    Cf=sub(add([q(half*(k+4)),1],scale(D,-half)),Pf)
    Z=[0,1]

    def fifth_pair(v,w):
        # Regular scaled f equation, as a polynomial in the fifth defect.
        bv,mv=q(ev(B,v)),q(ev(m,v))
        bw,mw=q(ev(B,w)),q(ev(m,w))
        assert bv and mv
        coeff=q(v-half*bv*inv(eta))
        C0=q(ev(f0,w)-coeff*mw)
        C1=q(ev(Cf,w)+coeff*bw)
        return [q(mv*C0),q(mv*C1+bv*k*half*ev(U,w)),q(-bv*k*half)]

    def graph(t):
        value=q(ev(B,t))
        assert value and q(ev(m,t))
        return q(ev(m,t)*inv(value))

    def divide_clock(fixed):
        Q,rem=divrem(sub(scale(Bn,ev(R,fixed)),scale(R,ev(Bn,fixed))),[-fixed,1])
        assert not rem and len(Q)==3 and Q[-1]
        return Q

    for w in gs:
        # When the fourth defect is zero, the only two possible fifth defects
        # follow g(g-U)=0; at an old clock the nonzero old read is a duplicate.
        for a in [0]+([q(ev(U,w))] if w not in (1,r) else []):
            lam=q(ev(B,w)*a-ev(m,w))
            AA=add([q(ev(e0,w)+a*ev(Ce,w))],scale(B,q(lam*inv(eta))))
            CC=add([q(ev(f0,w)+a*ev(Cf,w)),lam],scale(B,q(-half*lam*inv(eta))))
            yield "zero4",norm(sub(mul(e0,CC),mul(f0,AA)),m),None,None
        if w!=1:  # The fixed-clock branch at w=1 has v=1, not an outsider.
            v=q((2*w+1)*inv(3))
            assert v not in (1,r,outside)
            gv=graph(v)
            Q=fifth_pair(v,w)
            degree=2
            if w==r:
                Q,rem=divrem(Q,[-q(ev(U,w)),1])
                assert not rem
                degree=1
            yield "fixed4",None,[v],(degree,Q,U,T,[v],[w],[q(gv-ev(U,v))],[1],Z,[1],[])
        if w not in (1,r):
            gw=graph(w)
            yield "free4",None,Z,(2,divide_clock(w),U,T,Z,[w],sub([gw],U),[1],[gw],[1],[])
    for v in gs:
        if v in (1,r):
            continue
        gv=graph(v)
        n4=[q(gv-ev(U,v))]
        w=q((3*v-1)*half)
        yield "fixed5",None,[w],(2,fifth_pair(v,w),U,T,[v],[w],n4,[1],Z,[1],[])
        yield "free5",None,Z,(2,divide_clock(v),U,T,[v],Z,n4,[1],[gv],[1],[])

def star_mixed_early_outsiders():
    place(2617,(41,1098,1309,1520,2577))
    counts=dict.fromkeys(("zero4","fixed4","free4","fixed5","free5"),0)
    products={name:[1,1,1] for name in counts}
    for ga in nodes:
        gs=[q(z*inv(ga)) for z in nodes]
        mesh=[q(c*ga**j) for j,c in enumerate(P)]
        for r in gs:
            if r==1:
                continue
            for name,exc,outside,model in star_mixed_models(ga,r):
                counts[name]+=1
                if name=="zero4":
                    assert exc
                    products[name][0]=q(products[name][0]*exc)
                    continue
                Q,unit=monic_graph(model,compose(mesh,outside))
                p3=null_model(model)
                F=[norm(probe_at(p3,z,0),Q) for z in gs]
                G=[norm(twice_probe(p3,z),Q) for z in gs]
                for j,val in enumerate((unit,prod_nonzero(F,5),prod_nonzero(G,5))):
                    products[name][j]=q(products[name][j]*val)
    assert counts=={"zero4":160,"fixed4":80,"free4":60,"fixed5":60,"free5":60}
    print("Width15 two early distinct outsiders, mixed STAR counts",counts)
    print("Exact cubic/graph, one-strict and twice-strict products at p2617",products)

def three_distinct_three_early_mixed_star_regular(*,historical=False):
    star_fifth_identities()
    prime,mesh=(2617,(41,1098,1309,1520,2577)) if historical else (10079,(613,2326,5040,7754,9467))
    place(prime,mesh)
    v=[0,1]
    w=[q(-half),q(3*half)]
    dw=sub(w,v)
    U=[q(-1),2,q(-half)]
    m=mu(U)
    UW=compose(U,w)
    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(g*inv(ga)) for g in nodes]
        marks=prod_nonzero([q(ev(G,s)) for G in (m,mu(m)) for s in gs],10)
        old,simple,live,clean_first,clean_second=[],[],[],[],[]
        for r in gs:
            if r==1:
                continue
            ex=q(4-r)
            k=q(4*r-2-r*r)
            assert r!=ex and ex not in gs and k
            T=[q(-k-2),q(k+6),q(-5),1]
            BW=compose(T,w)
            B=scale([q(-4-5*k),q(4+k)],inv(3*k))
            eta=q(2*inv(3*k))
            alpha=scale(B,inv(eta))
            cv=sub(v,scale(alpha,half))
            f2=q(k*half)
            data=([1,r,ex],U,m,gs,None,None,B,T,eta,None,None,None,None,None,None,None)
            for s in gs:
                G=q(ev(mu(m),s))
                R0,R1,H=[q(ev(mu(f),s)) for f in (U,[0]+U,T)]
                R=[R1,q(-R0)]
                ellw=sub(mul(alpha,R),mul(add([H],scale(alpha,R0)),dw))
                anum=add(mul(UW,ellw),mul(R,BW))
                J=add(scale(R,f2),scale(mul(sub(cv,[1]),dw),G))
                anchor,rem=divrem(sub(mul(mul(m,J),ellw),scale(mul(mul(B,R),anum),f2)),[-1,1])
                assert not rem and len(anchor)==7 and anchor[-1]
                p3,ell=late_ap_model(data,s,1,historical=historical)
                for a in (1,r):
                    old.append(norm(ell(a),anchor))
                for t in gs:
                    if t==s:
                        continue
                    Us,Ut=shifted_probe(p3,s,s),shifted_probe(p3,s,t)
                    cut=sub(mul(twice_probe(p3,s),Ut),mul(Us,twice_probe(p3,t)))
                    simple.append(norm(cut,anchor))
                    for a in gs:
                        if a in (1,r):
                            continue
                        J0,J1=late_ap_live(data,p3,ell,s,a,t)
                        live.append(norm(add(J0,mul(w,J1)),anchor))
            # The clean fifth pays its own quartic and its own literal first-five null.
            f0=mu([q(-half*(k+2)),q(half*(k+4)),q(-half)])
            Q5=sub(compose(f0,w),mul(cv,compose(m,w)))
            assert len(Q5)==5 and Q5[-1]
            R=mul(dw,UW)
            A=add(BW,mul(alpha,UW))
            L0,L1=add(mul(alpha,R),[0]+A),scale(A,-1)
            p3=[scale(add(add(scale(R,T[i]),scale(L0,(U+[0])[i])),
                          scale(L1,U[i-1] if i else 0)),-1) for i in range(4)]
            for s in gs:
                clean_first.append(norm(probe_at(p3,s,0),Q5))
                clean_second.append(norm(twice_probe(p3,s),Q5))
        receipts.append((marks,)+tuple(prod_nonzero(A,k) for A,k in
                        ((old,40),(simple,80),(live,240),(clean_first,20),(clean_second,20))))
    print(f"Width15 three early distinct outsiders, nonzero-kappa regular mixed STAR: p{prime}")
    print("Old-label 160, simple 320, live 960, clean-fifth first/twice 80 each:",receipts)


def three_distinct_three_early_mixed_star_clean_fourth():
    star_fifth_identities()
    place(2203,(537,740,1102,1464,1667))
    U=[q(-1),2,q(-half)]
    m=mu(U)
    roots=(959,1664,1792)
    assert len(set(roots))==3 and scale(m,inv(m[-1]))==mul(mul([-roots[0],1],[-roots[1],1]),[-roots[2],1])
    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(g*inv(ga)) for g in nodes]
        Pg=[q(c*ga**i) for i,c in enumerate(P)]
        dirty_first,dirty_next,both_first,both_twice,head,basis,cross=[],[],[],[],[],[],[]
        for v in roots:
            Pv,Jv=q(ev(Pg,v)),q(ev(U,v))
            assert Pv and Jv
            dirty_model=scale(mul([-v,1],U),-1)
            for s in gs:
                dirty_first.append(q(ev(mu(dirty_model),s)))
                for t in gs:
                    if t!=s:
                        dirty_next.append(q(ev(mu(mul([-s,1],dirty_model)),t)))
            # Either the other root of the same monic cubic or the affine fixed phase.
            for phase,w in [(0,w) for w in roots if w!=v]+[(1,q((3*v-1)*half))]:
                assert v!=w
                Pw,Uw=q(ev(Pg,w)),q(ev(U,w))
                assert Pw
                Jw=q(Uw-(w-v-2)*phase*ev(m,w))
                for r in gs:
                    if r==1:
                        continue
                    k=q(4*r-2-r*r)
                    assert k and q(4-r) not in gs
                    T=[q(-k-2),q(k+6),q(-5),1]
                    R=q((w-v)*Jv*Uw)
                    L=[q(v*ev(T,w)*Jv-w*ev(T,v)*Uw),q(ev(T,v)*Uw-ev(T,w)*Jv)]
                    model=scale(add(scale(T,R),mul(U,L)),-1)
                    M1=mu(model)
                    M2=mu(M1)
                    for s in gs:
                        both_first.append(q(ev(M1,s)))
                        both_twice.append(q(ev(M2,s)))
                # The same weighted-coefficient Cramer test, now with two old exterior reads.
                Lq=[q(v*w),q(-v-w),1]
                Jq=scale([q(w*Jv-v*Jw),q(Jw-Jv)],inv(w-v))
                models=[Lq,[0]+Lq,[0,0]+Lq,scale(Jq,-1)]
                W=[q(Pw*ev(mu(f),v)-Pv*ev(mu(f),w)) for f in models]
                c=[0,0,0,1]
                def At(s):
                    return q(Pw*Jv*(v-s)-Pv*Jw*(w-s))
                for s in gs:
                    a=[q(ev(f,s)) for f in models]
                    T=[q(ev(mu(f),s)) for f in models]
                    head.append(At(s))
                    basis.append(det([a,c,W,T]))
                    for t in gs:
                        if t!=s:
                            S=[q(ev(mu(f),t)) for f in models]
                            Da,Dc,Dw,Dt=_binary_next_cross_minors(a,c,W,T,S,det)
                            cross.append(q(-Dw*At(t)*Da+Dt*(t-s)*Dc))
        receipts.append(tuple(prod_nonzero(A,k) for A,k in ((dirty_first,15),(dirty_next,60),
                        (both_first,180),(both_twice,180),(head,45),(basis,45),(cross,180))))
    print("Width15 three early distinct outsiders, nonzero-kappa clean fourth mixed STAR: p2203")
    print("Dirty fifth 60/240; both clean 720/720, weighted line/basis/cross 180/180/720:",receipts)


def three_distinct_three_early_both_initial_star():
    star_fifth_identities()
    place(5113,(79,1986,2557,3128,5035))
    U=[q(-1),2,q(-half)]
    m=mu(U)
    m2=mu(m)
    E=mu([q(-1),1])
    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(g*inv(ga)) for g in nodes]
        old=prod_nonzero([q(ev(P,s)) for P in (m,m2) for s in gs],10)
        clean4,clean5,leads,early,simple,live=[],[],[],[],[],[]
        for g0 in gs:
            if g0==1:
                continue
            pairs=((g0,q((3*g0-1)*half)),(q((2*g0+1)*inv(3)),g0))
            for v,w in pairs:
                mv=q(ev(m,v))
                clean4.append(mv)
                clean5.append(q(2*ev(E,w)+(v-5)*ev(m,w)))
                A=[q(2*(v-1)),q(half*(v-5))]
                for s in gs:
                    R0,R1=q(ev(m,s)),q(ev(mu([0]+U),s))
                    R=q(R1-v*R0)
                    Gam=q(ev(m2,s))
                    L=[q(2*(w-1)*R),q(A[1]*R-(ev(E,s)+A[1]*R0)*(w-v))]
                    a1=q(ev(U,w)*L[1]+R*(w-1))
                    Z=q(half*R-(v-5)*(w-v)*Gam*inv(4))
                    # The dirty fifth polynomial has the exact old kappa factor.
                    F=sub(scale(L,q(mv*Z)),scale(A,q(R*a1*inv(3))))
                    assert len(F)==2 and F[1]
                    leads.append(F[1])
                    k=q(-F[0]*inv(F[1]))
                    T=[q(-k-2),q(k+6),q(-5),1]
                    alpha=q(ev(A,k))
                    assert q(k*(k-1)*(w-v)*alpha*mv*ev(T,v)*ev(T,w))
                    eta=q(2*inv(3*k))
                    d=q(ev(mu(T),s)+alpha*R0)
                    ell=[q(alpha*R+v*d),q(-d)]
                    p3=sub(scale(T,-R),mul(ell,U))
                    M1=mu(p3)
                    M2=mu(M1)
                    assert q(ev(M1,s))==0
                    early.append(q(k*(k-1)*ev(ell,1)*ev(ell,g0)*ev(ell,w)))
                    assert early[-1]
                    gv=q(mv*inv(eta*alpha))
                    gw=q(-ev(p3,w)*inv(ev(ell,w)))
                    # The full four true E4 nulls, symmetric in the two early outside labels.
                    bank=[]
                    for g,C in (([1],0),([0,1],0),([0,0,1],0),([],1)):
                        _,pold=divrem(scale(add(mul(U,g),scale(mul(U,U),C)),-1),T)
                        pv=q((-gv*ev(g,v)-C*gv*gv-ev(pold,v))*inv(ev(T,v)))
                        pw=q((-gw*ev(g,w)-C*gw*gw-ev(pold,w))*inv(ev(T,w)))
                        b=q((pw-pv)*inv(w-v))
                        profile=add(pold,mul(T,[q(pv-v*b),b]))
                        bank.append((g,C,profile,mu(profile)))
                    chain=mu(mul([-s,1],p3))
                    Us,Ss=q(ev(chain,s)),q(ev(M2,s))
                    Ps=[q(ev(F,s)) for _,_,F,_ in bank]
                    Rs=[q(ev(Q,s)) for _,_,_,Q in bank]
                    observations=[]
                    for a in gs:
                        if a in (1,g0):
                            continue
                        d=q(ev(ell,a))
                        assert d
                        qa=q(-ev(p3,a)*inv(d))
                        observations.append([q(ev(F,a)+qa*ev(g,a)+C*qa*qa) for g,C,F,_ in bank])
                    for t in gs:
                        if t==s:
                            continue
                        simple.append(q(Ss*ev(chain,t)-Us*ev(M2,t)))
                        Rt=[q(ev(Q,t)) for _,_,_,Q in bank]
                        live.extend(det([Ps,A0,Rs,Rt]) for A0 in observations)
        receipts.append((old,)+tuple(prod_nonzero(F,k) for F,k in
                        ((clean4,8),(clean5,8),(leads,40),(early,40),(simple,160),(live,480))))
    print("Width15 three early distinct outsiders, nonzero-kappa both-initial STAR: p5113")
    print("Clean fourth/fifth 32/32, affine kappa 160, simple 640, full-null live 1920:",receipts)


def zero_kappa_star_rank_three():
    place(211,(55,82,106,130,157))
    assert pow(2,(p-1)//2,p)==p-1
    T=[-2,6,-5,1]
    y,z=(2,1),(2,q(-1)) # two conjugate roots in theta^2=2
    hy,hz=(half,half),(half,q(-half))
    def quad_mul(a,b):
        return q(a[0]*b[0]+2*a[1]*b[1]),q(a[0]*b[1]+a[1]*b[0])
    def quad_prod(factors):
        out=(1,0)
        for a in factors:
            out=quad_mul(out,a)
        return out
    def quad_poly(f,t):
        out=(0,0)
        for a in reversed(f):
            c,d=quad_mul(out,t)
            out=(q(c+a),d)
        return out

    receipt=[]
    for ga in nodes:
        gauss=[q(r*inv(ga)) for r in nodes]
        mesh=[q(c*ga**j) for j,c in enumerate(P)]
        Py,Pz=quad_poly(mesh,y),quad_poly(mesh,z)
        assert Py!=(0,0) and Pz!=(0,0)
        cross=[]
        for j,a in enumerate(gauss):
            for b in gauss[j+1:]:
                c0,d0=quad_prod((Py,hz,(z[0]-a,z[1]),(z[0]-b,z[1])))
                c1,d1=quad_prod((Pz,hy,(y[0]-a,y[1]),(y[0]-b,y[1])))
                cross.append(q((c0-c1)**2-2*(d0-d1)**2))
        first,second=[],[]
        for a in gauss:
            if a==1:
                continue
            first.append(q(ev(mu(T),a)))
            for b in gauss:
                if b not in (1,a):
                    second.append(q(ev(mu(mul(T,[-a,1])),b)))
        receipt.append(tuple(prod_nonzero(vals,n) for vals,n in
                             ((cross,10),(first,4),(second,12))))
    assert len(receipt)==5
    print("Width15 zero-kappa STAR rank three: 50/20/60 at p211",receipt)


def padded_syl(f,g,d,e):
    assert len(f)<=d+1 and len(g)<=e+1
    f=f+[0]*(d+1-len(f))
    g=g+[0]*(e+1-len(g))
    return det([[0]*i+w+[0]*(n-1-i) for w,n in ((f,e),(g,d)) for i in range(n)])

def ap_paid_model(data):
    _,U,_,_,_,_,_,T,_,pe,pf,_,_,e0,f0,_=data
    ac,bc,e,f=fourth_residue_data(data)
    ce,cf=sub(ac,pe),sub(bc,pf)
    ze,re=divrem(add(e0,mul(U,ce)),T)
    zf,rf=divrem(add(f0,mul(U,cf)),T)
    assert not re and not rf and len(ze)<=2 and len(zf)<=2
    return ce,cf,ze,zf,e,f

def ap_repeat_paid_fifth_poly(data,fit,v,w):
    _,U,_,_,_,_,B,_,eta,*_=data
    ce,cf,_,_,e,f=fit
    alpha=scale(compose(B,v),inv(eta))
    beta=add(v,scale(alpha,U[2]))
    bw=q(ev(B,w))
    E=add([q(ev(ce,w))],scale(alpha,bw))
    F=add([q(ev(cf,w))],scale(beta,bw))
    return sub(mul(f,E),mul(e,F))


def ap_paid_cut(data,fit,v,w,t,power,degree,*,formal=False):
    _,U,m,_,_,_,B,T,eta,_,_,_,_,_,_,_=data
    ce,cf,ze,zf,e,f=fit
    def phi(poly):
        for _ in range(power):
            poly=mu(poly)
        return q(ev(poly,t))
    u0,u1,h=phi(U),phi([0]+U),phi(T)
    R=sub([u1],scale(v,u0))
    bv,mv=compose(B,v),compose(m,v)
    alpha=scale(bv,inv(eta))
    beta=add(v,scale(alpha,U[2]))
    diff=sub(w,v)
    D=add(scale(diff,h),mul(alpha,sub(scale(w,u0),[u1])))
    if not formal and len(w)==1 and not q(ev(T,w[0])):
        # Repeated old fifth clock: the real fifth defect differs from U(w).
        return 1,padded_syl(D,ap_repeat_paid_fifth_poly(data,fit,v,w[0]),1,3)

    C=q(eta*h+B[0]*u0+(B+[0])[1]*u1)
    S=sub(mul(compose(U,w),D),mul(compose(T,w),R))
    def quotient(Z,c,a,z):
        F=sub(sub(mul(compose(Z,w),mul(D,D)),
                  mul(mul(R,compose(c,w)),D)),scale(mul(mul(a,diff),D),C))
        F=add(mul(mv,F),mul(mul(mul(bv,compose(z,v)),R),S))
        Q,rem=divrem(F,diff)
        assert not rem
        return Q
    E,F=quotient(ze,ce,alpha,e),quotient(zf,cf,beta,f)
    return (C,E,F) if formal else (C,padded_syl(E,F,degree,degree))

def ap_mixed_early_outsiders():
    place(10079,(613,2326,5040,7754,9467))
    vfree=[0,1]
    receipt=[]
    for missing in (1,2):
        zero4,clean4,repeat4,new4,clean5,new5=[],[],[],[],[],[]
        for frame in early_frames(True,missing):
            data=forward_model(frame,True)
            x,U,m,gs,_,_,B,T,eta,_,_,_,_,e0,f0,affine=data
            fit=ap_paid_model(data)
            for w in gs:
                A0,C0=affine(w,0)
                assert len(A0)<=2 and len(C0)<=2
                clean4.append(det([(c+[0,0])[:2] for c in (A0,C0)]))
                repeat=w in x
                for a in [0]+([] if repeat else [q(ev(U,w))]):
                    A,C=affine(w,a)
                    zero4.append(norm(sub(mul(e0,C),mul(f0,A)),m))
                for t in gs:
                    for r in (1,2):
                        unit,cut=ap_paid_cut(data,fit,vfree,[w],t,r,5)
                        (repeat4 if repeat else new4).append(q(unit*cut))
            for _,v,_,_,_,x3,xg,V,_,_,_ in fourth_frames(frame,True):
                E,F=clean_pair(solve(V,x3),solve(V,xg))
                clean5.append(norm(F,E))
                for t in gs:
                    for r in (1,2):
                        unit,cut=ap_paid_cut(data,fit,[v],vfree,t,r,2)
                        new5.append(q(unit*cut))
        receipt.append(tuple(prod_nonzero(items,n) for items,n in
            ((zero4,128),(clean4,80),(repeat4,320),(new4,480),(clean5,48),(new5,480))))
    print("Width15 two early distinct outsiders, mixed AP: p10079")
    print("Zero4/clean4/repeat4/new4/clean5/new5 counts per early slot: 128/80/320/480/48/480")
    print("Exact guarded products, early slots 2 and 3:",receipt)


def late_ap_resultant(data,fit,s,power):
    # Characteristic-zero w-degree <= 2: interpolate its coefficients at 0,1,2.
    rows=[ap_paid_cut(data,fit,[0,1],[a],s,power,5,formal=True) for a in range(3)]
    assert len({r[0] for r in rows})==1 and rows[0][0]
    assert all(len(p)<=6 for row in rows for p in row[1:])
    def coeffs(i):
        a,b,c=[r[i] for r in rows]
        d=scale(add(sub(c,scale(b,2)),a),half)
        return a,sub(sub(b,a),d),d
    E,F=coeffs(1),coeffs(2)
    h=sub(mul(E[2],F[0]),mul(F[2],E[0]))
    j=sub(mul(E[2],F[1]),mul(F[2],E[1]))
    k=sub(mul(E[1],F[0]),mul(F[1],E[0]))
    R=sub(mul(h,h),mul(j,k))
    assert len(R)==19
    return R,E,F

def late_ap_model(data,s,power,*,historical=False):
    _,U,_,_,_,_,B,T,eta,_,_,_,_,_,_,_=data
    def phi(b):
        for _ in range(power):
            b=mu(b)
        return q(ev(b,s))
    u0,u1,h=phi(U),phi([0]+U),phi(T)
    al=scale(B,inv(eta))
    a=add([h],scale(al,u0))
    b=add([0,h],scale(al,u1))
    R=[u1,q(-u0)]
    # True F=-R*T+ell*(g-U), so the scalar model is -R*T-ell*U.
    # This historical branch preserves archived stdout only; it is not that model.
    sign=1 if historical else -1
    p3=[sub(scale(sub(scale(b,(U+[0])[j]),scale(a,U[j-1] if j else 0)),sign),scale(R,T[j]))
        for j in range(4)]
    if not historical:
        assert power in (1,2)
        assert not (probe_at(p3,s,0) if power==1 else twice_probe(p3,s))
    return p3,lambda t:sub(b,scale(a,t))

def eval_model(p3,t):
    out=[]
    for j,c in enumerate(p3):
        out=add(out,scale(c,q(t**j)))
    return out

def shifted_probe(p3,s,t):
    return sub(probe_at(p3,t,1),scale(probe_at(p3,t,0),s))

def late_ap_live(data,p3,ell,s,a,t):
    x,U,m,_,_,_,B,T,eta,_,_,_,_,_,_,_=data
    alpha=scale(B,inv(eta))
    d,n=ell(a),scale(eval_model(p3,a),-1)
    nu=sub(n,scale(d,q(ev(U,a))))
    mt=scale(mul(T,m),eta)
    model=[add([T[j]],scale(alpha,(U+[0])[j])) for j in range(4)]
    # Fit (Nf-mu p)/g at the three actual early reads and at the fourth.
    V=[[1,b,q(b*b)] for b in x]
    Y=[scale(probe_at(p3,b,0),q(-inv(ev(U,b)))) for b in x]
    L=trans([solve(V,[(row+[0,0])[j] for row in Y]) for j in range(2)])
    Lv=add(L[0],add([0]+L[1],[0,0]+L[2]))
    H=scale(add(mul(B,polynomial_probe(p3,[0,1],0)),mul(m,Lv)),-1)
    J=add(mul(mt,add(mul(probe_at(p3,a,0),mul(d,d)),
                     mul(mul(n,d),eval_model(L,a)))),mul(mul(mul(n,nu),B),H))
    A=mul(mul(mt,d),sub(scale(d,q(ev(T,a))),mul(alpha,nu)))
    Us,Ut=shifted_probe(p3,s,s),shifted_probe(p3,s,t)
    err=sub(mul(twice_probe(p3,s),Ut),mul(Us,twice_probe(p3,t)))
    ps,lt=eval_model(p3,s),probe_at(p3,t,0)
    def read(w):
        Ds,Dt=shifted_probe(model,w,s),shifted_probe(model,w,t)
        us=scale(eval_model(model,s),s-w)
        g=sub(mul(ps,sub(mul(Us,Dt),mul(Ds,Ut))),mul(mul(us,Us),lt))
        return add(mul(J,g),scale(mul(mul(A,ps),err),a-w))
    v0=read(0)
    return v0,sub(read(1),v0)

def gcd_poly(a,b):
    a,b=add(a,[]),add(b,[])
    while b:
        _,r=divrem(a,b)
        a,b=b,r
    return a

def double_single_alpha_early_repeat_fifth():
    place(1579,(403,772,790,808,1177))
    cuts=[[],[],[]]
    for arithmetic in (False,True):
        for slot in (1,2):
            count=0
            for frame in early_frames(arithmetic,slot):
                ga=frame[0]
                if ga==half:
                    continue
                count+=1
                data=forward_model(frame,arithmetic)
                _,_,m,gs,_,_,_,T,*_=data
                w=q(frame[slot]*inv(ga))
                assert q(ev(T,w))==0 and len(m)==4 and m[-1]
                fit=ap_paid_model(data)
                P=ap_repeat_paid_fifth_poly(data,fit,[0,1],w)
                cuts[0].append(norm(P,m))
                cuts[1].append(q(ev(mu(m),w)))
                for t in gs:
                    _,cut=ap_paid_cut(data,fit,[0,1],[w],t,1,1)
                    cuts[2].append(cut)
            assert count==(12 if arithmetic else 16)
    print("Width15 double/single alpha early and repeated fifth, beta fourth: p1579")
    print("56 clean fourth, 56 clean fifth, and 280 first strict padded cuts:",
          tuple(prod_nonzero(a,n) for a,n in zip(cuts,(56,56,280))))


def late_ap_retained_resultant(data,fit,R,ell,s):
    x,_,m,*_=data
    J=R
    for _ in range(2):
        J,r=divrem(J,m)
        assert not r
    roots,old=[],[]
    for a in x:
        d=ell(a)
        assert len(d)==2 and norm(d,m)
        v=q(-d[0]*inv(d[1]))
        assert v!=a
        roots.append(v)
        _,e,f=ap_paid_cut(data,fit,[v],[0,1],s,1,2,formal=True)
        e,r=divrem(e,[-a,1])
        f,h=divrem(f,[-a,1])
        assert not r and not h
        old.append(padded_syl(e,f,1,1))
        J,r=divrem(J,d)
        assert not r
    assert len(set(roots))==3 and len(J)==10
    return J,old


def late_ap_live_separates(data,p3,ell,s,a,t,J,E,F):
    L0,L1=late_ap_live(data,p3,ell,s,a,t)
    l00,l01,l11=mul(L0,L0),mul(L0,L1),mul(L1,L1)
    def elim(P):
        p0,p1,p2=P
        return add(sub(mul(p0,l11),mul(p1,l01)),mul(p2,l00))
    return len(gcd_poly(gcd_poly(J,elim(E)),elim(F)))==1


def ap_both_late_regular(*,historical=False):
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        x,U,m,gs,_,_,B,T,_,_,_,_,_,_,_,_=data
        fit=ap_paid_model(data)
        assert len(B)==2 and norm(fit[-2],m)
        fullclean,fulldirty,simple5,oldroot=[],[],[],[]
        live=0
        for s in gs:
            R,E,F=late_ap_resultant(data,fit,s,1)
            R2,_,_=late_ap_resultant(data,fit,s,2)
            p1,ell=late_ap_model(data,s,1,historical=historical)
            p2,_=late_ap_model(data,s,2,historical=historical)
            S=twice_probe(p1,s)
            assert len(S)==2
            fullclean.append(norm(R,S))
            J,old_fibres=late_ap_retained_resultant(data,fit,R,ell,s)
            oldroot.extend(old_fibres)
            U=shifted_probe(p1,s,s)
            for t in gs:
                if s==t:
                    continue
                Z=sub(mul(S,shifted_probe(p1,s,t)),mul(U,twice_probe(p1,t)))
                assert len(Z)==3
                simple5.append(norm(R,Z))
                for a in gs:
                    V=sub(scale(mul(eval_model(p2,s),twice_probe(p2,t)),q(s-a)),
                          mul(probe_at(p2,s,0),shifted_probe(p2,a,t)))
                    assert len(V)==3
                    fulldirty.append(norm(R2,V))
                    if a in x:
                        continue
                    assert late_ap_live_separates(data,p1,ell,s,a,t,J,E,F)
                    live+=1
        assert live==40
        receipt.append(tuple(prod_nonzero(a,n) for a,n in
                             ((fullclean,5),(fulldirty,100),(simple5,20),(oldroot,15))))
    assert len(receipt)==4
    print("Width15 both-late AP, regular all-dirty first five: p10079")
    print("20/400/80 causal norms, 60 old-root retentions and 160 live-dirty intersections")
    print("Exact norm and padded products by Gaussian diagonal:",receipt)


def late_ap_clean_fifth_model(data):
    _,U,m,_,_,_,B,T,eta,_,_,_,_,_,_,_=data
    Q,v_num=mu(m),mu([0]+U)
    assert len(Q)==5 and Q[-1]
    # v=v_num(w)/m(w). Clear only this denominator in p_3/Delta.
    delta=scale(U,-1)
    S=sub(mul([0,1],m),v_num)
    b=scale(add(scale(m,B[0]),scale(v_num,B[1])),inv(eta))
    a=sub(mul(T,m),mul(delta,b))
    c=sub(mul(mul(delta,b),[0,1]),mul(T,v_num))
    r=mul(delta,S)
    f=[add(add(scale(a,U[j-1] if j else 0),scale(c,(U+[0])[j])),scale(r,T[j]))
       for j in range(4)]
    return Q,v_num,f


def ap_both_late_clean_fifth():
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,_,m,gs,*_=data
        Q,_,f=late_ap_clean_fifth_model(data)
        unit=norm(m,Q)
        assert unit
        first=[norm(probe_at(f,t,0),Q) for t in gs]
        second=[norm(twice_probe(f,t),Q) for t in gs]
        receipt.append((unit,prod_nonzero(first,5),prod_nonzero(second,5)))
    assert len(receipt)==4
    print("Width15 both-late AP, dirty fourth/clean fifth: four quartics and 20/20 probes at p10079")
    print("Exact graph and probe products by Gaussian diagonal:",receipt)


def zero_kappa_star_binary_two_dirty():
    place(211,(55,82,106,130,157))
    cuts=[[],[],[]]  # normalized 1 absent / tested / in the visible pair
    for ga in nodes:
        gs=[q(z*inv(ga)) for z in nodes]
        for i,a in enumerate(gs):
            for b in gs[:i]:
                S=mul(mul([2,-4,1],[-a,1]),[-b,1])
                probe=mu(S)
                assert len(S)==5 and S[-1]==1 and len(probe)==6 and probe[-1]==inv(5)
                for t in gs:
                    if t in (a,b):
                        continue
                    k=0 if 1 not in (a,b,t) else (1 if t==1 else 2)
                    cuts[k].append(q(ev(probe,t)))
    products=tuple(prod_nonzero(c,n) for c,n in zip(cuts,(60,30,60)))
    print("Width15 binary zero-kappa STAR, two dirty with unequal h: p211")
    print("60/30/60 true first-clean probes:",products)


def ap_both_late_clean_fourth_dirty_fifth():
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        _,U,m,gs,_,_,_,_,_,_,_,_,_,_,_,_=late_model(ga)
        # Actual scalar model of (X-v)(g-U), with v taken modulo the full cubic m.
        p3=[[q(-U[j-1]) if j else 0,(U+[0])[j]] for j in range(4)]
        first=[norm(probe_at(p3,t,0),m) for t in gs]
        second=[norm(shifted_probe(p3,s,t),m) for s in gs for t in gs if s!=t]
        receipt.append((prod_nonzero(first,5),prod_nonzero(second,20)))
    assert len(receipt)==4
    print("Width15 both-late AP, clean fourth/dirty fifth: 20/80 cubic probes at p10079")
    print("Exact first and shifted products by Gaussian diagonal:",receipt)


def zero_kappa_star_binary_equal_h():
    place(211,(55,82,106,130,157))
    T=[-2,6,-5,1]
    cuts=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        for b in gs:
            if b==1:
                continue
            tb,jb=q(ev(T,b)),q(ev(mu(T),b))
            assert tb and jb
            p1=mul(T,[-b,1])
            p2=sub(scale(T,q((b-1)**2)),scale([1,-2,1],tb))
            m1,m2=mu(p1),mu(p2)
            for t in gs:
                if t in (1,b):
                    continue
                def read(m):
                    return q(ev(m,t)),q(5*(t-1)*ev(m,b)-12*(b-t)*jb*ev(m,1))
                a,c=read(m1)
                d,e=read(m2)
                cuts.append(q(a*e-d*c))
    print("Width15 binary zero-kappa STAR, the equal-h two-dirty gate: p211")
    print("60 paid first/second Gaussian reads:",prod_nonzero(cuts,60))



def ap_clean_pair_algebra(data):
    _,U,m,_,_,_,B,_,eta,_,_,_,_,e0,_,_=data
    alpha=scale(B,inv(eta))
    raw=[]
    for k in range(5):
        u=(U+[0,0])[k]
        mk=(m+[0])[k]
        A=sub([(e0+[0])[k]],scale(alpha,mk))
        J=[q(u+2*mk-(m[k-1] if k else 0)),mk]
        raw.append(sub(mul(U,A),mul(e0,J)))
    return ap_cubic_pair_algebra(m,[0,1],raw)


def ap_cubic_pair_algebra(m,old,raw):
    def red(A):
        return divrem(A,m)[1]
    def vm(A,B):
        return red(mul(A,B))
    # Exact monic w-old factor in the coefficient algebra of the old cubic.
    Q=[[] for _ in range(4)]
    Q[-1]=red(raw[-1])
    for k in range(2,-1,-1):
        Q[k]=red(add(raw[k+1],vm(old,Q[k+1])))
    assert not red(add(raw[0],vm(old,Q[0])))
    unit=norm(Q[-1],m)
    assert unit
    n=len(m)-1
    inv_lead=solve(trans([(vm([0]*j+[1],Q[-1])+[0]*n)[:n] for j in range(n)]),
                   [1]+[0]*(n-1))
    Q=[vm(c,inv_lead) for c in Q]
    assert Q[-1]==[1]

    return (unit,)+ap_monic_nested_algebra(m,Q)


def ap_monic_nested_algebra(m,Q):
    assert m[-1] and Q[-1]==[1]
    n,k=len(m)-1,len(Q)-1
    def red(A):
        return divrem(A,m)[1]
    def vm(A,B):
        return red(mul(A,B))
    def reduce(A):
        A=[red(c) for c in A]
        while A and not A[-1]:
            A.pop()
        while len(A)>k:
            j=len(A)-k-1
            a=A.pop()
            for i in range(k):
                A[j+i]=sub(A[j+i],vm(a,Q[i]))
            while A and not A[-1]:
                A.pop()
        return A
    def plus(A,B):
        return reduce([add(a,b) for a,b in zip(A+[[]]*max(0,len(B)-len(A)),
                                              B+[[]]*max(0,len(A)-len(B)))])
    def times(A,B):
        if not A or not B:
            return []
        C=[[] for _ in range(len(A)+len(B)-1)]
        for j,a in enumerate(A):
            for k,b in enumerate(B):
                C[j+k]=add(C[j+k],vm(a,b))
        return reduce(C)
    def smul(A,b):
        return reduce([scale(a,b) for a in A])
    def get_norm(A):
        matrix=[]
        for j in range(k):
            for i in range(n):
                R=reduce([[]]*j+[red([0]*i+c) for c in A])+[[]]*k
                matrix.append([a for c in R[:k] for a in (c+[0]*n)[:n]])
        return det(matrix)
    return reduce,plus,times,smul,get_norm

def ap_distinct_outer_polynomials(arith):
    plus,times,sc,nm,basis,flatten=arith
    def ap(A,B):
        n=max(len(A),len(B))
        return [plus(a,b) for a,b in zip(A+[[]]*(n-len(A)),B+[[]]*(n-len(B)))]
    def ps(A,a):
        return [times(c,a) for c in A]
    def neg(A):
        return [sc(c,-1) for c in A]
    def pm(A,B):
        C=[[]]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                C[i+j]=plus(C[i+j],times(a,b))
        return C
    def pe(A,a):
        t=[]
        for c in reversed(A):
            t=plus(c,times(t,a))
        return t
    def strict(A):
        return ap([[]]+[sc(a,inv(i+1)) for i,a in enumerate(A)],neg(A))
    def strip(A,roots):
        for a in roots:
            C=list(A)
            for j in range(len(C)-2,-1,-1):
                C[j]=plus(C[j],times(a,C[j+1]))
            assert not C[0]  # exact chronological root, not a residue-only degree drop
            A=C[1:]
        return A
    def syl(A,B,d,e):
        assert len(A)<=d+1 and len(B)<=e+1
        mat=[]
        for pol,n in ((A,e),(B,d)):
            for i in range(n):
                for b in basis:
                    row=[[]]*i+ps(pol,b)
                    row+=[[]]*(d+e-len(row))
                    mat.append([x for a in row for x in flatten(a)])
        return det(mat)
    return ap,ps,neg,pm,pe,strict,strip,syl


def ap_three_distinct_mixed_clean_pair(data,ga):
    _,U,m,gs,_,_,_,T,*_=data
    lead,_,plus,times,sc,norm2=ap_clean_pair_algebra(data)
    v,w=[[0,1]],[[],[1]]
    one=[[1]]
    arith=(plus,times,sc,norm2,[one],lambda _:[])
    ap,ps,neg,pm,pe,strict,_,_=ap_distinct_outer_polynomials(arith)
    def const(c):
        return sc(one,c)
    def lift(f):
        return [const(c) for c in f]
    Pg=lift([q(c*ga**i) for i,c in enumerate(P)])
    U0,m0,T0=map(lift,(U,m,T))
    Uv,Uw=pe(U0,v),pe(U0,w)
    Jv,Jw=Uv,plus(Uw,times(plus(plus(v,sc(w,-1)),const(2)),pe(m0,w)))
    assert lead
    return (lead,)+_ap_three_early_weighted_clean_pair(arith,gs,Pg,U0,T0,v,w,Jv,Jw)


def _ap_three_early_weighted_clean_pair(arith,gs,Pg,U0,T0,v,w,Jv,Jw):
    from itertools import permutations
    plus,times,sc,norm2,units,_=arith
    one=units[0]
    ap,ps,neg,pm,pe,strict,_,_=ap_distinct_outer_polynomials(arith)
    def const(c):
        return sc(one,c)
    Uv,Uw=pe(U0,v),pe(U0,w)
    Pv,Pw=pe(Pg,v),pe(Pg,w)
    def product(items):
        a=one
        for b in items:
            a=times(a,b)
        return a
    def determinant(A):
        R=[]
        for row in permutations(range(len(A))):
            odd=sum(row[i]>row[j] for i in range(len(A)) for j in range(i+1,len(A)))%2
            term=product(A[i][a] for i,a in enumerate(row))
            R=plus(R,sc(term,-1) if odd else term)
        return R
    dvw=plus(w,sc(v,-1))
    outside=norm2(product((Pv,Pw,Jv,dvw)))
    R=product((dvw,Uv,Uw))
    Tv,Tw=pe(T0,v),pe(T0,w)
    Z0,Z1=times(Tw,Uv),times(Tv,Uw)
    L=[plus(times(v,Z0),sc(times(w,Z1),-1)),plus(Z1,sc(Z0,-1))]
    f=neg(ap(ps(T0,R),pm(L,U0)))
    assert not pe(f,v) and not pe(f,w)
    M1,M2=strict(f),strict(strict(f))

    # The same checked four-minor worker, with a common (w-v) scale.
    C=ps(pm([sc(v,-1),one],[sc(w,-1),one]),dvw)
    J=[plus(times(w,Jv),sc(times(v,Jw),-1)),plus(Jw,sc(Jv,-1))]
    models=[C,[[]]+C,[[],[]]+C,neg(J)]
    R=list(map(strict,models))
    W=[plus(times(Pw,pe(F,v)),sc(times(Pv,pe(F,w)),-1)) for F in R]
    c=[[],[],[],dvw]
    A0,A1=times(Pw,Jv),sc(times(Pv,Jw),-1)
    def At(x):
        return plus(times(A0,plus(v,sc(x,-1))),times(A1,plus(w,sc(x,-1))))
    first,twice,weighted,basis,cross=[],[],[],[],[]
    for s in gs:
        sx=const(s)
        first.append(norm2(pe(M1,sx)))
        twice.append(norm2(pe(M2,sx)))
        weighted.append(norm2(At(sx)))
        psx,Rs=[pe(F,sx) for F in models],[pe(F,sx) for F in R]
        basis.append(norm2(determinant([psx,c,W,Rs])))
        for t in gs:
            if t==s:
                continue
            tx=const(t)
            St=[pe(F,tx) for F in R]
            Da,Dc,Dw,Dt=_binary_next_cross_minors(psx,c,W,Rs,St,determinant)
            cut=plus(sc(product((Dw,At(tx),Da)),-1),sc(times(Dt,Dc),t-s))
            cross.append(norm2(cut))
    assert outside
    return (outside,)+tuple(prod_nonzero(A,n) for A,n in
        ((first,5),(twice,5),(weighted,5),(basis,5),(cross,20)))


def ap_three_distinct_three_early_mixed():
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for missing in (1,2):
        frames,live=0,0
        guards,old,simple,clean5,twice5,clean4,shift4,pair=[],[],[],[],[],[],[],[]
        for frame in early_frames(True,missing):
            ga=frame[0]
            if ga==half:
                continue
            frames+=1
            data=forward_model(frame,True)
            x,U,m,gs,_,_,B,*_=data
            fit=ap_paid_model(data)
            assert len(B)==2 and B[-1]
            guards.extend((norm(fit[-2],m),norm(U,m)))
            Q5,_,p5=late_ap_clean_fifth_model(data)
            guards.append(norm(m,Q5))
            p4=[[q(-U[j-1]) if j else 0,(U+[0])[j]] for j in range(4)]
            for s in gs:
                R,E,F=late_ap_resultant(data,fit,s,1)
                p3,ell=late_ap_model(data,s,1)
                J,old_fibres=late_ap_retained_resultant(data,fit,R,ell,s)
                old.extend(old_fibres)
                M2=twice_probe(p3,s)
                US=shifted_probe(p3,s,s)
                clean4.append(norm(probe_at(p4,s,0),m))
                clean5.append(norm(probe_at(p5,s,0),Q5))
                twice5.append(norm(twice_probe(p5,s),Q5))
                for t in gs:
                    if s==t:
                        continue
                    Z=sub(mul(M2,shifted_probe(p3,s,t)),mul(US,twice_probe(p3,t)))
                    assert len(Z)==3
                    simple.append(norm(Z,J))
                    shift4.append(norm(shifted_probe(p4,s,t),m))
                    for a in gs:
                        if a in x:
                            continue
                        assert late_ap_live_separates(data,p3,ell,s,a,t,J,E,F)
                        live+=1
            pair.append(ap_three_distinct_mixed_clean_pair(data,ga))
        assert frames==12 and live==720
        row=tuple(prod_nonzero(A,n) for A,n in
            ((guards,36),(old,180),(simple,240),(clean5,60),(twice5,60),(clean4,60),(shift4,240)))
        receipt.append(row+tuple(prod_nonzero(list(A),12) for A in zip(*pair)))
    print("Width15 three early distinct outsiders, nonzero-kappa mixed AP: p10079")
    print("Each early slot: 12 frames; 36 guards, 180 old, 240 simple, 720 live, clean fifth 60/60")
    print("Clean fourth 60/240; both clean lead/support 12/12, strict/twice/head/basis 60 each, cross 240")
    print("Exact products, early slots 2 and 3:",receipt)


def ap_distinct_clean_sixth_cuts(arith,f,Pg,roots,gs,pair=None):
    plus,times,sc,nm,basis,_=arith
    ap,ps,neg,pm,pe,strict,strip,syl=ap_distinct_outer_polynomials(arith)
    R=strict(f)
    S=strict(R)
    w=roots[-1]
    Pw,Sw=pe(Pg,w),pe(S,w)
    if pair is None:
        assert len(roots)==1 and not pe(f,w) and not pe(R,w)
        C=Pw
        F=R
        H=ap(ps(S,sc(Pw,-1)),ps(Pg,Sw))
        guards=(nm(Pw),)
        de=(3,5)
    else:
        assert len(roots)==2
        v=roots[0]
        Jv,Jw=pair
        Pv,Sv,Rv=pe(Pg,v),pe(S,v),pe(R,v)
        assert not pe(f,v) and not pe(f,w)
        assert times(Jw,Rv)==times(Jv,pe(R,w))
        D=plus(times(Pv,Jw),sc(times(Pw,Jv),-1))
        theta=plus(times(times(w,Pv),Jw),sc(times(times(v,Pw),Jv),-1))
        nu=times(plus(v,sc(w,-1)),times(Jv,Jw))
        A=plus(times(Sw,Jv),sc(times(Sv,Jw),-1))
        B=plus(times(Pw,Sv),sc(times(Pv,Sw),-1))
        C=times(D,Rv)
        F=ap(ps(pm([sc(theta,-1),D],R),Jv),ps(Pg,sc(times(nu,Rv),-1)))
        H=ap(ap(ps(S,sc(C,-1)),ps(Pg,sc(times(A,Rv),-1))),ps(R,sc(times(B,Jv),-1)))
        guards=(nm(D),nm(Rv))
        de=(3,4)
    assert all(guards)
    F=strip(F,roots)
    first=nm(F[-1])
    assert first
    # Negative of Mf(s) as a polynomial in the literal sixth clock.
    reads,cert=[],[]
    for s in gs:
        def at(A):
            return pe(A,sc(basis[0],s))
        Rs,Ss,fs=at(R),at(S),at(f)
        assert nm(Rs) and nm(Ss)
        minus_Ms=[plus(fs,sc(Rs,2-s)),Rs]
        Q=strip(ap(ps(f,times(C,Ss)),pm(H,minus_Ms)),roots)
        reads.append(nm(Q[-1]))
        cert.append(syl(F,Q,*de))
    return guards+(first,prod_nonzero(reads,5),prod_nonzero(cert,5))


def ap_distinct_regular_live_cuts(data,ga,*,historical=False):
    x,U,m,gs,_,_,_,T,*_=data
    fit=ap_paid_model(data)
    quotient,remainder=divrem([q(c*ga**i) for i,c in enumerate(P)],T)
    assert not remainder and len(quotient)==3
    interp=[[q(i**j) for j in range(7)] for i in range(7)]
    icoeff=trans([solve(interp,[int(i==j) for i in range(7)]) for j in range(7)])
    r_guard,w_guard,lead,cuts=[],[],[],[]
    for s in gs:
        R,E,F=late_ap_resultant(data,fit,s,1)
        p3,ell=late_ap_model(data,s,1,historical=historical)
        r=[q(ev(mu([0]+U),s)),q(-ev(mu(U),s))]
        old=(m,*(ell(z) for z in x))
        r_guard.extend(norm(r,x) for x in old)
        assert r[-1]
        C=R
        for factor in (m,*old,r):
            C,remainder=divrem(C,factor)
            assert not remainder
        assert len(C)==9
        def red(a):
            return divrem(a,C)[1]
        def plus(a,b):
            return red(add(a,b))
        def times(a,b):
            return red(mul(a,b)) if a and b else []
        def sc(a,b):
            return red(scale(a,b))
        def flatten(a):
            return (a+[0]*8)[:8]
        basis=[[0]*i+[1] for i in range(8)]
        def nm(a):
            return norm(a,C)
        arith=(plus,times,sc,nm,basis,flatten)
        ap,ps,neg,pm,pe,_,strip,syl=ap_distinct_outer_polynomials(arith)
        d=red(sub(mul(E[2],F[1]),mul(F[2],E[1])))
        n=red(sub(mul(F[2],E[0]),mul(E[2],F[0])))
        w_guard.append(nm(d))
        assert w_guard[-1]
        inv_d=solve(trans([flatten(times(d,b)) for b in basis]),flatten([1]))
        v,w=[0,1],times(n,inv_d)
        p3r=list(map(red,p3))
        L=[red(ell(0)),red(sub(ell(1),ell(0)))]
        S=pm([[a] if a else [] for a in quotient],pm(L,L))
        Dv,Dw=times(r,pe(p3r,v)),times(r,pe(p3r,w))
        Nv,Nw=sc(pe(S,v),-1),sc(pe(S,w),-1)
        A=ap(ps([w,[-1]],times(Nv,Dw)),ps([sc(v,-1),[1]],times(Nw,Dv)))
        hull=strip(ap(ps(S,times(plus(w,sc(v,-1)),times(Dv,Dw))),ps(pm(p3r,A),r)),(v,w))
        assert len(hull)==3
        lead.append(nm(hull[-1]))
        for t in gs:
            if t==s:
                continue
            vals=[]
            for a in range(7):
                j,k=late_ap_live(data,p3,ell,s,a,t)
                vals.append(plus(red(j),times(w,red(k))))
            live=[]
            for row in icoeff:
                b=[]
                for c,a in zip(row,vals):
                    b=plus(b,sc(a,c))
                live.append(b)
            cuts.append(syl(hull,live,2,6))
    return tuple(prod_nonzero(a,n) for a,n in ((r_guard,20),(w_guard,5),(lead,5),(cuts,20)))


def binary_distinct_polynomials(K):
    s,a,d,m,n,iv,*_=K
    zero=s(0)
    def raw(x):
        return x if x else zero
    def box(x):
        return x if x!=zero else []
    def plus(x,y):
        return box(a(raw(x),raw(y)))
    def times(x,y):
        return box(m(raw(x),raw(y)))
    def sc(x,y):
        return times(x,s(y))
    def nm(x):
        return n(raw(x))
    arith=(plus,times,sc,nm,[s(1),(0,1)],raw)
    ap,ps,neg,pm,pe,strict,strip,_=ap_distinct_outer_polynomials(arith)
    def trim(A):
        A=[box(raw(x)) for x in A]
        while A and not A[-1]:
            A.pop()
        return A
    def remainder(A,B):
        B=trim(B)
        v=iv(B[-1])
        A=trim(A)
        while len(A)>=len(B):
            i=len(A)-len(B)
            A=trim(ap(A,[[]]*i+neg(ps(B,times(A[-1],v)))))
        return A
    def ideal(A,degree,*others):
        # Full leading degree of the characteristic-zero anchor is paid.
        A=trim(A)
        assert len(A)==degree+1 and nm(A[-1])
        receipt=nm(A[-1])
        for B in others:
            B=remainder(B,A)
            while B:
                A,B=B,remainder(A,B)
        assert len(A)==1
        return receipt
    def interp(roles,values):
        ans=[]
        for x,v in zip(roles,values):
            a0,c=[s(1)],s(1)
            for y in roles:
                if x!=y:
                    a0=pm(a0,[sc(y,-1),s(1)])
                    c=times(c,plus(x,sc(y,-1)))
            ans=ap(ans,ps(a0,times(v,iv(c))))
        return ans
    def minors(A,B,C):
        out=[]
        for i,j in ((1,2),(1,3),(2,3)):
            result=[]
            for k,u,v in ((0,i,j),(i,j,0),(j,0,i)):
                result=ap(result,pm(A[k],ap(pm(B[u],C[v]),neg(pm(B[v],C[u])))))
            out.append(result)
        return out
    return raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,minors


def three_distinct_binary_two_visible():
    place(1579,(403,772,790,808,1177))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,evk,nk,lnk,_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,_,ideal,interp,_=binary_distinct_polynomials(K)
    receipts=[]
    for is_ap in (True,False):
        if is_ap:
            y,z,hy,hz,Q,U,bh,mm,mm2,B,_=zero_kappa_ap_models(K)
            bh1=iv(bh)
        else:
            y,z=(2,1),(2,q(-1))
            hy,hz=(half,half),(half,q(-half))
            Q=[s(2),s(-4),s(1)]
            U,mm=ps(Q,s(-half)),strict(ps(Q,s(-half)))
            bh1=s(3*inv(4))
        by_diag=[]
        for ga in nodes:
            gs=[q(x*inv(ga)) for x in nodes]
            Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
            Py=raw(pe(Pg,y))
            assert n(Py) and nm(pe(Pg,z))
            if is_ap:
                Ct={v:ap0_binary_fourth_coeff(K,U,bh1,mm,mm2,B,v) for v in gs}
            guards,repeat,fresh=[],[],[]
            for vv in gs:
                v=s(vv)
                hv=m(raw(pe(mm,v)),bh1)
                jv=m(raw(pe(U,v)),s(-1 if is_ap else -half))
                for ww in gs:
                    if ww==vv:
                        continue
                    w=s(ww)
                    if is_ap:
                        _,hw,jw=ap0_binary_gaussian_fifth(K,U,bh1,mm,B,Ct,vv,ww)
                    else:
                        assert q(3*vv-2*ww-1)
                        hw,jw=m(raw(pe(mm,w)),bh1),m(raw(pe(U,w)),s(-half))
                    roles=(y,z,v,w)
                    heights=(hy,hz,hv,hw)
                    def fit(values):
                        arr=[raw(x) for x in values]
                        F,_=clean_f5_h_quadratic(K,y,z,hy,hz,Q,[raw(x) for x in Pg],v,w,hv,hw,arr)
                        c=m(d(arr[0],m(hy,raw(pe(F,y)))),iv(Py))
                        return F,box(c)
                    A,c=fit([[],[],jv,jw])
                    C,d0=fit([[],[],m(v,jv),m(w,jw)])
                    p0=neg(interp(roles,heights) if is_ap else mm)
                    b0=s(1 if is_ap else 4*inv(3))
                    R,S= strict(p0),strict(strict(p0))
                    Rx=strict([[]]+p0)
                    ra,rb=[m(d(s(0),raw(pe(R,x))),iv(h)) for x,h in zip(roles[:2],heights[:2])]
                    L0=lnk(y,ra,z,rb)
                    dj=m(d(d(s(0),raw(pe(R,v))),m(hv,raw(pe(L0,v)))),iv(jv))
                    L=ap(L0,ps(A,dj))
                    N0=neg(ap(R,ps(Pg,times(dj,c))))
                    rel=strip(ap(pm(ap([[]]+A,neg(C)),N0),pm(pm([sc(d0,-1),c],Pg),L)),roles)
                    f6=ap(ps(N0,b0),pm(p0,L))
                    guards.extend((ideal(rel,3,L,N0),ideal(rel,3,f6)))
                    D1,k1=fit([sc(pe(S,x),-1) for x in roles])
                    D20,k20=fit([sc(pe(Rx,x),-1) for x in roles])
                    D21,k21=fit([pe(R,x) for x in roles])
                    B1=ap(pm(ap(S,ps(Pg,k1)),L),pm(N0,D1))
                    B2=ap(pm(ap(ap(Rx,neg([[]]+R)),pm([k20,k21],Pg)),L),pm(N0,ap(D20,[[]]+D21)))
                    for ss in gs:
                        x=s(ss)
                        rs=pe(R,x)
                        assert nm(rs)
                        ss0,rxs=pe(S,x),pe(Rx,x)
                        M0=[plus(sc(rs,ss-2),sc(pe(p0,x),-1)),sc(rs,-1)]
                        lx=pe(L,x)
                        M1=[plus(sc(lx,ss-2),sc(b0,-1)),sc(lx,-1)]
                        if ss in (vv,ww):
                            f0=ap(ps(f6,pe(D1,x)),pm(B1,M1))
                            g0=ap(pm(f6,[pe(D20,x),pe(D21,x)]),pm(B2,M1))
                            repeat.append(ideal(rel,3,f0,g0))
                        else:
                            f0=ap(ps(f6,ss0),pm(B1,M0))
                            g0=ap(pm(f6,[rxs,sc(rs,-1)]),pm(B2,M0))
                            fresh.append(ideal(rel,3,f0,g0))
            by_diag.append(tuple(prod_nonzero(v,nr) for v,nr in ((guards,40),(repeat,40),(fresh,60))))
        receipts.append(by_diag)
    print("Binary one-dirty with two h-visible Gauss clocks: p1579, AP and STAR")
    print("200 anchors with 2 sixth guards, 400 repeat and 600 fresh roles:",receipts)


def three_distinct_binary_one_visible():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,_,ideal,interp,minors=binary_distinct_polynomials(K)
    y,z,one=(2,1),(2,q(-1)),s(1)
    roles=(y,z,one)
    heights=(half,half),(half,q(-half)),s(-5*inv(16))
    Q,X1=[s(2),s(-4),one],[s(-1),one]
    T=pm(Q,X1)
    R,Rx=strict(T),strict([[]]+T)
    B=[s(-10*inv(3)),s(2)]
    H0=ps(pm(X1,X1),s(half))
    lam0=strip(neg(ap(pm(X1,R),pm(B,H0))),roles)
    assert nm(pe(R,s(5*inv(3))))
    def hfit(A):
        return interp(roles,[times(sc(pe(A,x),-1),iv(h)) for x,h in zip(roles,heights)])
    def transfer(pieces):
        all_w,all_h=[],[]
        for coef,poly in pieces:
            all_w=ap(all_w,pm(coef,poly))
            all_h=ap(all_h,pm(coef,hfit(poly)))
        num=strip(ap(pm(B,all_w),neg(pm(R,all_h))),roles)
        def at(x):
            ans=[]
            for coef,poly in pieces:
                ans=ap(ans,ps(coef,pe(poly,x)))
            return ans
        return num,at
    b1,W1=transfer([([one],Rx),([[],s(-1)],R)])
    b2,W2=transfer([(neg(B),strict(H0)),(neg(lam0),R)])

    U=ps(Q,s(-half))
    ppsi=ap(ps(U,s(5*inv(6))),ps(X1,s(-2*inv(3))))
    pvec=[T,[[]]+T,neg(H0),neg(ppsi)]
    Wvec=list(map(strict,pvec))
    Avec=list(map(hfit,Wvec))
    dvec=[sc(pe(w,one),-12*inv(5)) for w in Wvec]
    assert not any(ap(Avec[0],neg(B)))
    receipts=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
        D2=interp(roles,[times(pe(Pg,x),iv(h)) for x,h in zip(roles,heights)])
        hull=strip(ap(pm(B,Pg),pm(R,D2)),roles)
        low=[]
        for u in gs:
            if u!=1:
                x=s(u)
                cross=ap(pm(W1(x),b2),neg(pm(W2(x),b1)))
                low.append(ideal(hull,3,cross))

        H,D=strip(Pg,(one,)),strip(D2,(one,))
        J=neg(ap(pm(R,D),pm(B,H)))
        Kvec=[neg(ap(ap(pm(D,w),pm(H,ai)),ps(J,di))) for w,ai,di in zip(Wvec,Avec,dvec)]
        jzero=ideal(strip(J,(y,z)),3,*(strip(k,(y,z)) for k in Kvec[1:]))
        ad=[pm(D,T),[[]]+pm(D,T),ap(pm(D,pvec[2]),pm(X1,H)),
            ap(ap(pm(D,pvec[3]),J),ps(H,s(-4*inv(3))))]
        outside_first,gauss_first,gauss_repeat,gauss_fresh=[],[],[],[]
        for ss in gs:
            x=s(ss)
            wb=[[pe(w,x)] for w in Wvec]
            if ss==1:
                b=strip(ap(ps(ad[0],wb[2][0]),neg(ps(ad[2],wb[0][0]))),roles)
                c=strip(ap(ps(ad[0],wb[3][0]),neg(ps(ad[3],wb[0][0]))),roles)
                one_repeat=ideal([wb[1][0],sc(wb[0][0],-1)],1,b,c)
                continue
            co=[ap(ps(pm(J,X1),di),ps(ki,s(ss-1))) for di,ki in zip(dvec,Kvec)]
            f=[strip(v,roles+roles+(x,)) for v in minors(ad,wb,co)]
            outside_first.append(ideal(f[0],4,*f[1:]))

            jb=sc(pe(R,x),-1)
            assert nm(jb) and nm(pe(T,x))
            us=[[pe(T,x)],[times(x,pe(T,x))],[pe(pvec[2],x)],[plus(pe(pvec[3],x),jb)]]
            cb=[]
            for w,di in zip(Wvec,dvec):
                slope=times(plus(sc(pe(w,x),-1),sc(times(di,jb),-1)),iv(times(jb,s(ss-1))))
                cb.append([plus(di,sc(slope,-1)),slope])
            f=[strip(v,roles+(x,)) for v in minors(us,[ap(pm(D,w),pm(H,a0)) for w,a0 in zip(Wvec,Avec)],cb)]
            gauss_first.append(ideal(f[0],3,*f[1:]))
            for rr in gs:
                z1=s(rr)
                if rr in (1,ss):
                    gauss_repeat.append(nm(plus(pe(Wvec[1],z1),sc(pe(R,z1),-ss))))
                else:
                    f=minors(us,[[pe(w,z1)] for w in Wvec],[[pe(v,z1)] for v in cb])
                    gauss_fresh.append(next((nm(v[0]) for v in f if v and nm(v[0])),0))
        receipts.append((prod_nonzero(low,4),jzero,one_repeat)+tuple(prod_nonzero(v,nr)
                         for v,nr in ((outside_first,4),(gauss_first,4),(gauss_repeat,8),(gauss_fresh,12))))
    print("Binary one-dirty STAR with one h-visible Gauss clock: p211")
    print("Low-Kj 20, high-Kj zero 5 / unit repeat 5 / each exterior border 20 / Gaussian 40,60:",receipts)


def three_distinct_three_early_zero_kappa_nonbinary_ap():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,_=binary_distinct_polynomials(K)
    y,z,hy,hz,Q,U,bh,m0,m2,B,T=zero_kappa_ap_models(K)
    one=s(1)
    X3=[s(-3),one]
    hw=ap(pm(X3,m0),neg(U))
    f5=strip(ap(ps(pm(X3,m2),bh),neg(pm(B,hw))),(y,z))
    assert len(trim(f5))==4 and nm(trim(f5)[-1])
    R0=interp((y,z,one),(hy,hz,times(pe(m0,one),iv(bh))))
    mb,mT=strict(R0),strict(T)
    den=ps(pm(X3,T),bh)
    N0=ap(hw,neg(ps(pm(X3,R0),bh)))
    receipt=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
        Py,Pz=times(pe(Pg,y),iv(hy)),times(pe(Pg,z),iv(hz))
        cuts,rank=[],[]
        for t in gs:
            b=s(t)
            d2=interp((y,z,b),(Py,Pz,[]))
            A=ap(ps(den,pe(mb,b)),ps(N0,pe(mT,b)))
            C=ap(ps(pm(X3,Pg),bh),neg(pm(hw,d2)))
            cuts.append(ideal(f5,3,A))
            rank.append(ideal(f5,3,C))
        receipt.append((prod_nonzero(cuts,5),prod_nonzero(rank,5)))
    print("Width15 three distinct non-Gauss labels early, zero-kappa nonbinary AP: p211")
    print("25 first clean Gaussian and 25 invariant-carrier tests:",receipt)


def three_distinct_three_early_zero_kappa_binary_many_dirty():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,_=binary_distinct_polynomials(K)
    y,z,hy,hz,Q,U,bh,m0,m2,B,T=zero_kappa_ap_models(K)
    one=s(1)
    F=strip(ap(ps(U,pe(B,one)),pm([one,one],ap(pm(B,m0),neg(ps(m2,bh))))),(y,z))
    assert len(trim(F))==4 and nm(trim(F)[-1])
    Ustar=[s(-1),s(2),s(-half)]
    Mstar=strict(Ustar)
    receipt=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
        D2=interp((y,z,one),(times(pe(Pg,y),iv(hy)),times(pe(Pg,z),iv(hz)),[]))
        H=strip(ap(ps(Pg,bh),neg(pm(m0,D2))),(y,z,one))
        assert len(trim(H))==3
        clean_ap=[nm(pe(m2,s(w))) for w in gs]
        clean_star=[nm(plus(sc(pe(Mstar,s(w)),w-7),sc(pe(Ustar,s(w)),-3))) for w in gs]
        receipt.append((prod_nonzero(clean_star,5),prod_nonzero(clean_ap,5),ideal(F,3,H)))
    print("Width15 three distinct outsiders early, zero-kappa binary with three dirty: p211")
    print("25 STAR Gaussian fifth, 25 AP Gaussian fifth, 5 AP dirty fifth ideals:",receipt)


def _three_early_binary_visible_carrier_tests(wider):
    if wider:
        place(1579,(403,772,790,808,1177))
    else:
        place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,_=binary_distinct_polynomials(K)
    one=s(1)
    receipts=[]
    for is_ap in (True,False):
        if is_ap:
            y,z,hy,hz,Q,U,bh,m0,m2,B,T=zero_kappa_ap_models(K)
            C0=ap(pm(B,m0),neg(ps(m2,bh)))
            if not wider:
                F=strip(ap(ps(U,pe(B,one)),pm([one,one],C0)),(y,z))
                j5=ap([s(-half)],ps([one,one],sc(pe(m0,one),-1)))
                F1=strip(ap(ps(U,times(bh,pe(m2,one))),neg(pm(C0,j5))),(y,z))
                H2=interp((y,z,one),(hy,hz,[]))
                MH,MT=strict(H2),strict(T)
                MX,MQ=strict([[]]+Q),strict(Q)
        else:
            y,z,hy,hz=(2,1),(2,q(-1)),(half,half),(half,q(-half))
            Q=[s(2),s(-4),one]; U=ps(Q,s(-half)); m0=strict(U); bh=s(4*inv(3))
        rows=[]
        for ga in nodes:
            Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
            Py,Pz=times(pe(Pg,y),iv(hy)),times(pe(Pg,z),iv(hz))
            gs=[q(x*inv(ga)) for x in nodes]
            a0,a1,a2,a3=[],[],[],[]
            for w in gs:
                b=s(w)
                if not wider:
                    if is_ap:
                        a0.append(ideal(F,3,[pe(MX,b),sc(pe(MQ,b),-1)]))
                        if w!=1:
                            a1.append(ideal(F1,3,ap(ps(T,times(bh,pe(MH,b))),
                                                    ps(ap(m0,neg(ps(H2,bh))),pe(MT,b)))))
                    elif w==1:
                        continue
                D=interp((y,z,b),(Py,Pz,[]))
                h_s=times(pe(m0,b),iv(bh))
                j_s=sc(pe(U,b),-1 if is_ap else -half)
                hull=ap(ps(Pg,bh),neg(pm(m0,D)))
                H=strip(hull,(y,z,b))
                for rho in gs if wider else (1,):
                    r=s(rho)
                    Xr=[sc(r,-1),one]
                    k=times(sc(j_s,w-rho),iv(raw(times(h_s,pe(Q,b)))))
                    if is_ap:
                        bs=[s(-w-2),one]
                        Cv=times(pe(C0,b),iv(raw(times(bh,pe(U,b)))))
                        a5=ap(pm(pm(Xr,D),m2),neg(pm(Pg,ap(pm(Xr,B),ps(Q,times(Cv,k))))))
                        b5=ap(pm(pm(Xr,D),ap(U,neg(pm(bs,m0)))),
                              pm(Pg,ap(ps(Q,k),ps(pm(Xr,bs),bh))))
                        a2.append(ideal(strip(a5,(y,z,b,r)),3,strip(b5,(y,z,b,r))))
                        if wider and rho==w:
                            # Then j vanishes on the exterior axes, impossible at a true fourth.
                            continue
                        bs0=[s(w-2),s(-1)]
                        A4=ap(ps(U,pe(B,b)),neg(pm(bs0,C0)))
                        B4=ap(ps(U,plus(times(bh,pe(m2,b)),sc(times(pe(B,b),pe(m0,b)),-1))),
                              ps(C0,pe(U,b)))
                        C4=ap(ps(pm(bs0,m0),s(rho-w)),ps(Xr,times(U[2],pe(Q,b))))
                        D4=ap(ps(m0,sc(pe(U,b),w-rho)),neg(ps(Xr,times(U[2],times(pe(Q,b),pe(m0,b))))))
                        a3.append(ideal(H,2,strip(ap(pm(A4,D4),neg(pm(B4,C4))),(y,z,b))))
                        if wider:
                            J=ap([sc(pe(U,r),-1)],ps([s(rho-2),s(-1)],pe(m0,r)))
                            fifth=strip(ap(pm(C0,J),neg(ps(U,times(bh,pe(m2,r))))),(y,z))
                            a0.append(ideal(H,2,fifth))
                    else:
                        zero_tap=strip(ap(ps(Xr,pe(m0,b)),ps(m0,s(rho-w))),(b,))
                        a0.append(ideal(H,2,zero_tap))
                        if not wider or rho!=w and w!=1:
                            a1.append(nm(pe(hull,s((2*w+1)*inv(3)))))
                        if w!=1:
                            v=s((3*w-1)*half)
                            Dv,mv,Uv,Qv=pe(D,v),pe(m0,v),pe(U,v),pe(Q,v)
                            Jn=plus(sc(times(bh,times(plus(v,sc(r,-1)),plus(v,s(-w-2)))),-1),
                                    sc(times(k,Qv),-2))
                            J0=plus(times(bh,times(plus(v,sc(r,-1)),Uv)),sc(times(k,times(Qv,mv)),2))
                            n0=plus(times(bh,pe(Pg,v)),sc(times(Dv,mv),-1))
                            a2.append(nm(plus(times(Jn,n0),sc(times(Dv,J0),-1))))
                        if wider and rho!=w and rho!=1:
                            a3.append(nm(pe(hull,s((2*rho+1)*inv(3)))))
            if wider:
                tests=((a2,25),(a3,20),(a0,20)) if is_ap else ((a0,25),(a2,20),(a1,16),(a3,16))
            else:
                tests=((a0,5),(a1,4),(a2,5),(a3,5)) if is_ap else ((a0,4),(a1,4),(a2,4))
            rows.append(tuple(prod_nonzero(r,nr) for r,nr in tests))
        receipts.append(rows)
    return receipts


def three_distinct_three_early_binary_two_dirty_carriers():
    receipts=_three_early_binary_visible_carrier_tests(False)
    print("Binary two dirty and three distinct early: carrier cases at p211")
    print("AP unequal-h / invisible zero-Kj / visible fifth / visible fourth; STAR visible three phases:",receipts)


def _binary_next_cross_minors(at,c,W,T,S,det):
    return (det([S,c,W,T]),det([at,S,W,T]),det([at,c,S,T]),det([at,c,W,S]))


def _binary_three_early_null_tools(K):
    from itertools import permutations
    s,_,_,_,_,iv,*_=K
    _,_,plus,times,sc,_,ap,ps,neg,pm,_,_,_,_,_,_,_=binary_distinct_polynomials(K)
    one=s(1)
    def prod(A):
        r=[one]
        for b in A:
            r=pm(r,b)
        return r
    def add(A,B):
        nr=max(len(A),len(B))
        return [ap(a,b) for a,b in zip(A+[[]]*(nr-len(A)),B+[[]]*(nr-len(B)))]
    def scale(A,b):
        return [pm(a,b) for a in A]
    def ev(A,x):
        r=[]
        for a in reversed(A):
            r=ap(a,ps(r,x))
        return r
    def ev_parameter(A):
        r=[]
        for a in reversed(A):
            r=ap(a,[[]]+r)
        return r
    def mu(A):
        return add([[]]+[ps(a,s(inv(i+1))) for i,a in enumerate(A)],[neg(a) for a in A])
    def det(A,product=prod):
        nr=len(A)
        val=[]
        for perm in permutations(range(nr)):
            odd=sum(perm[i]>perm[j] for i in range(nr) for j in range(i+1,nr))%2
            entry=product(A[i][j] for i,j in enumerate(perm))
            val=ap(val,neg(entry) if odd else entry)
        return val
    def nulls(roles,den,heights,moving_h,js,moving_j):
        # Common multiplier: denominator times the product of the three fixed-node differences.
        Delta=prod([sc(x,-1),one] for x in roles)
        def X_minus_v(A):
            return add([[]]+[[x] for x in A],[[[],sc(x,-1)] for x in A])
        def fit(values,moving):
            out=scale([[a] for a in Delta],moving)
            for x,f in zip(roles,values):
                other=[a for a in roles if a!=x]
                small=prod([sc(a,-1),one] for a in other)
                d=times(plus(x,sc(other[0],-1)),plus(x,sc(other[1],-1)))
                coeff=pm(ps(small,sc(iv(d),-1)),f)
                out=add(out,scale(X_minus_v(small),coeff))
            return [neg(a) for a in out]
        weight=pm(Delta,den)
        profiles=[scale(X_minus_v(Delta),weight),fit(heights,moving_h),
                  fit([ps(a,x) for x,a in zip(roles,heights)],[[]]+moving_h),fit(([],[],js),moving_j)]
        return profiles,list(map(mu,profiles)),[[],[],[],weight]
    def next_cross(at,c,W,T,S,minus_B,dist,product=prod):
        Da,Dc,Dw,Dt=_binary_next_cross_minors(at,c,W,T,S,lambda M:det(M,product))
        return ap(product((Dw,minus_B,Da)),ps(product((Dt,Dc)),dist))
    return prod,ev,ev_parameter,det,nulls,next_cross


def three_distinct_three_early_binary_two_dirty_high_kj(one_dirty=False):
    from itertools import combinations
    place(1579,(403,772,790,808,1177))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,_,ideal,interp,_=binary_distinct_polynomials(K)
    one=s(1)
    _,poly_eval,_,determinant,nulls,next_cross=_binary_three_early_null_tools(K)
    receipts=[]
    invisible=[]
    for is_ap in (True,False):
        if is_ap:
            y,z,hy,hz,Q,U,bh,m0,m2,B,T=zero_kappa_ap_models(K)
            C0=ap(pm(B,m0),neg(ps(m2,bh)))
        else:
            y,z,hy,hz=(2,1),(2,q(-1)),(half,half),(half,q(-half))
            Q=[s(2),s(-4),one]; U=ps(Q,s(-half)); m0=strict(U); bh=s(4*inv(3))
        rows,low_rows=[],[]
        for ga in nodes:
            gs=[q(x*inv(ga)) for x in nodes]
            heads,dirty_sixth,clean_sixth,clean_fresh=[],[],[],[]
            low=[]
            for w in gs:
                if not is_ap and w==1:
                    continue
                b=s(w)
                us,ms=pe(U,b),pe(m0,b)
                jw=ps([plus(sc(ms,w-2),sc(us,-1)),sc(ms,-1)],s(1 if is_ap else half))
                if is_ap:
                    F=strip(ap(pm(C0,jw),neg(ps(U,times(bh,pe(m2,b))))),(y,z))
                    def check(*B):
                        return ideal(F,3,*B)
                else:
                    v=s((2*w+1)*inv(3))
                    def check(*B):
                        return next((nm(pe(A,v)) for A in B if nm(pe(A,v))),0)
                hv=ps(m0,iv(bh))
                jv=ps(U,s(-1 if is_ap else -half))
                models,prim,c=nulls((y,z,b),[one],([hy],[hz],[]),hv,jw,jv)
                W=[poly_eval(a,b) for a in prim]
                heads.extend((check(jw),check(*W[:3])))
                for t in gs:
                    if t==w:
                        continue
                    x=s(t)
                    T0=[poly_eval(p,x) for p in prim]
                    if one_dirty:
                        low.append(check(T0[1]))
                    dirty_rows=(W,c,T0)
                    mr=[determinant([[row[i] for i in ix] for row in dirty_rows])
                        for ix in combinations(range(4),3)]
                    dirty_sixth.append(check(*mr))
                    at=[poly_eval(p,x) for p in models]
                    clean_sixth.append(check(*T0))
                    clean_sixth.append(check(determinant([at,c,W,T0])))
                    for ss in gs:
                        if ss in (w,t):
                            continue
                        S=[poly_eval(p,s(ss)) for p in prim]
                        G0=next_cross(at,c,W,T0,S,ps(jw,s(ss-w)),s(ss-t))
                        clean_fresh.append(check(G0))
            nr=5 if is_ap else 4
            rows.append(tuple(prod_nonzero(v,count) for v,count in
                              ((heads,2*nr),(dirty_sixth,4*nr),(clean_sixth,8*nr),(clean_fresh,12*nr))))
            if one_dirty:
                low_rows.append(prod_nonzero(low,4*nr))
        receipts.append(rows)
        invisible.append(low_rows)
    if one_dirty:
        print("Binary one dirty and no h-visible Gaussian: p1579")
        print("AP / STAR shared head, clean-sixth, fresh seventh, high-Kj:",
              [[(r[0],r[2],r[3]) for r in rows] for rows in receipts])
        print("AP / STAR low-Kj fresh strict fits:",invisible)
    else:
        print("Binary equal-h two dirty and no h-visible Gauss, nonzero Kj: p1579")
        print("AP / STAR actual head, dirty-sixth, clean-sixth, fresh seventh:",receipts)


def _three_early_binary_common_visible_line_tests():
    place(1579,(403,772,790,808,1177))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,_,_=binary_distinct_polynomials(K)
    one=s(1)
    receipts=[]
    for is_ap in (True,False):
        if is_ap:
            y,z,hy,hz,Q,U,bh,m0,m2,B,T=zero_kappa_ap_models(K)
            V=strip(ap(pm(B,m0),neg(ps(m2,bh))),(y,z))
            assert len(trim(V))==3 and nm(V[-1])
        else:
            Q=[s(2),s(-4),one]
            m0=strict(ps(Q,s(-half)))
            m2=strict(m0)
        XQ=[[]]+Q
        mXQ,mQ=strict(XQ),strict(Q)
        rows=[]
        for ga in nodes:
            gs=[q(x*inv(ga)) for x in nodes]
            mark=prod_nonzero([nm(pe(m2,s(t))) for t in gs],5)
            sixth,run,repeat,fresh=[],[],[],[]
            for w in gs:
                if not is_ap and w==1:
                    continue
                b=s(w)
                for outside_fourth in (False,True):
                    if is_ap:
                        v=[[],one] if outside_fourth else [b]
                        if outside_fourth:
                            D=ap([times(U[2],pe(B,b))],neg(pm([s(w-2),s(-1)],V)))
                            degree=3
                        else:
                            D=ap(ps(B,U[2]),ps([s(w+2),s(-1)],pe(V,b)))
                            degree=1
                        C=ps([plus(V[1],times(V[2],b)),V[2]],U[2])
                    else:
                        v=[s((2*w+1)*inv(3))] if outside_fourth else [b]
                    for t in gs:
                        tx=s(t)
                        mt=pe(m2,tx)
                        Rt=ap([pe(mXQ,tx)],ps(v,sc(pe(mQ,tx),-1)))
                        if is_ap:
                            anchor=ap(ps(D,mt),neg(pm(C,Rt)))
                            def paid(*A):
                                return ideal(anchor,degree,*A)
                        else:
                            def paid(*A):
                                return next(nm(F[0]) for F in map(trim,A) if F and len(F)==1 and nm(F[0]))
                        # The same scaled model p = mu m(t) (X-v)Q - mu((X-v)Q)(t) m.
                        def read(mF,XQF,QF,x):
                            return ap(ps(ap([pe(XQF,x)],ps(v,sc(pe(QF,x),-1))),mt),
                                      ps(Rt,sc(pe(mF,x),-1)))
                        ph=lambda x:read(m0,XQ,Q,x)
                        rh=lambda x:read(m2,mXQ,mQ,x)
                        first=lambda x:read(strict(m2),strict(mXQ),strict(mQ),x)
                        shift=lambda F:strict(pm([sc(tx,-1),one],F))
                        second=lambda x:read(shift(m0),shift(XQ),shift(Q),x)
                        W=(first,second)
                        h=neg(ph(b))
                        if t!=w:
                            sixth.append(paid(ph(tx)))
                        for u in gs:
                            if u==t:
                                continue
                            x=s(u)
                            M=ap(neg(ph(x)),ps(rh(x),s(u-t-2)))
                            if t==w:
                                tests=[ap(pm(h,F(x)),neg(pm(F(b),M))) for F in W]
                                chosen=run
                            elif u==w:
                                J=ap(h,ps(rh(b),s(w-t-2)))
                                tests=[ap(pm(ph(tx),F(b)),pm(F(tx),J)) for F in W]
                                chosen=repeat
                            else:
                                tests=[ap(pm(ph(tx),F(x)),pm(F(tx),M)) for F in W]
                                chosen=fresh
                            chosen.append(paid(*tests))
            counts=(40,40,40,120) if is_ap else (32,32,32,96)
            rows.append((mark,)+tuple(prod_nonzero(A,c) for A,c in zip((sixth,run,repeat,fresh),counts)))
        receipts.append(rows)
    return receipts


def three_distinct_three_early_binary_one_dirty_visible_low():
    print("Binary one dirty, exactly one h-visible Gaussian, zero Kj pools: AP and STAR at p1579")
    print("Two Gaussian directions, AP 125/100/100 and STAR 125/100/80/80:",
          _three_early_binary_visible_carrier_tests(True))
    print("One Gaussian line, AP 25/200/200/200/600 and STAR 25/160/160/160/480:",
          _three_early_binary_common_visible_line_tests())


def three_distinct_three_early_binary_one_dirty_visible_high():
    place(2203,(537,740,1102,1464,1667))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,_=binary_distinct_polynomials(K)
    _,ev,ev_parameter,det,nulls,next_cross=_binary_three_early_null_tools(K)
    one=s(1)
    receipts=[]
    for is_ap in (True,False):
        if is_ap:
            y,z,hy,hz,Q,U,b,m0,m2,B,T=zero_kappa_ap_models(K)
            C0=ap(pm(B,m0),neg(ps(m2,b)))
            V=strip(C0,(y,z))
            assert len(trim(V))==3 and nm(V[-1])
        else:
            y,z,hy,hz=(2,1),(2,q(-1)),(half,half),(half,q(-half))
            Q=[s(2),s(-4),one]
            U=ps(Q,s(-half)); m0=strict(U); b=s(4*inv(3))
        rows=[]
        for ga in nodes:
            Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
            vals=[times(pe(Pg,x),iv(h)) for x,h in ((y,hy),(z,hz))]
            gs=[q(x*inv(ga)) for x in nodes]
            assert all(nm(pe(m0,s(w))) for w in gs)
            low,phase,paid,head,cut=[],[],[],[],[]
            for w in gs:
                wx=s(w)
                roles=y,z,wx
                D=interp(roles,vals+[[]])
                hull=ap(ps(Pg,b),neg(pm(D,m0)))
                H=strip(hull,roles)
                assert len(trim(H))==3 and nm(trim(H)[-1])
                # If the unique h-bearing physical row is later, the head Gaussian fifth has h=0.
                for t in gs:
                    tx=s(t)
                    if is_ap:
                        J=ap([sc(pe(U,tx),-1)],ps([s(t-2),s(-1)],pe(m0,tx)))
                        F=strip(ap(pm(C0,J),neg(ps(U,times(b,pe(m2,tx))))),(y,z))
                        low.append(ideal(H,2,F))
                    elif t!=1:
                        low.append(nm(pe(hull,s((2*t+1)*inv(3)))))
                if not is_ap and w!=1:
                    phase.append(nm(pe(hull,s((2*w+1)*inv(3)))))
                # In AP these are the two outsider positions. In STAR they are the zero-tap
                # case in either position and the nonzero tap with outside fifth.
                for branch in range(2 if is_ap or w!=1 else 1):
                    if is_ap and branch==0:
                        anchor,degree=H,2
                        den=ap([times(U[2],pe(B,wx))],neg(pm([s(w-2),s(-1)],V)))
                        carry=ps([plus(V[1],times(V[2],wx)),V[2]],U[2])
                        paid.append(ideal(H,2,den,carry))
                        nf=ps(pm(carry,[sc(wx,-1),one]),pe(Q,wx))
                        Hx=ps(pm(den,m0),iv(b)); Jx=neg(pm(den,U))
                        Hw=ps(ap(ps(den,pe(m0,wx)),nf),iv(b))
                        Jw=neg(ap(ps(den,pe(U,wx)),pm([s(w-2),s(-1)],nf)))
                    elif is_ap or branch==1:
                        den=D
                        Hx=Pg
                        Hw=ps(D,times(pe(m0,wx),iv(b)))
                        Jw=ps(D,sc(pe(U,wx),-1 if is_ap else -half))
                        Jx=ps(neg(ap(pm(D,U),pm([s(-w-2),one],hull))),s(1 if is_ap else half))
                        if is_ap:
                            C=times(pe(C0,wx),iv(raw(times(b,pe(U,wx)))))
                            F=ap(ap(pm(D,m2),neg(pm(B,Pg))),ps(Jx,sc(C,-1)))
                            anchor,degree=strip(F,roles),3
                        else:
                            anchor,degree=[s((1-3*w)*half),one],1
                    else:
                        den=[one]
                        anchor,degree=H,2
                        Hx=ps(m0,iv(b)); Jx=ps(U,s(-half))
                        Hw=[times(pe(m0,wx),iv(b))]; Jw=[sc(pe(U,wx),-half)]
                    anchor=trim(anchor)
                    assert len(anchor)==degree+1 and nm(anchor[-1])
                    monic_inverse=iv(anchor[-1])
                    def remainder(A):
                        A=trim(A)
                        while len(A)>degree:
                            move=len(A)-degree-1
                            A=trim(ap(A,[[]]*move+neg(ps(anchor,times(A[-1],monic_inverse)))))
                        return A
                    def mul(A,B):
                        return remainder(pm(A,B))
                    def product(A):
                        z0=[one]
                        for f in A:
                            z0=mul(z0,f)
                        return z0
                    def check(*A):
                        return ideal(anchor,degree,*A)
                    models,primitives,c=nulls(roles,den,(ps(den,hy),ps(den,hz),Hw),Hx,Jw,Jx)
                    c=list(map(remainder,c))
                    def W(x):
                        return [remainder(ev(f,x)) for f in primitives]
                    Wx=[remainder(ev_parameter(f)) for f in primitives]
                    Wy,Wz,Ww=W(y),W(z),W(wx)
                    Qw=pe(Q,wx)
                    # Cleared barycentric evaluations of the exterior quadratic fit at w.
                    Ey=ps(pm([wx,s(-1)],[sc(z,-1),one]),
                          times(plus(z,sc(wx,-1)),iv(plus(y,sc(z,-1)))))
                    Ez=ps(pm([wx,s(-1)],[sc(y,-1),one]),
                          times(plus(y,sc(wx,-1)),iv(plus(z,sc(y,-1)))))
                    A0=product((Jw,Q,Hx))
                    A1=ps(mul(Hw,Jx),sc(Qw,-1))
                    B0=product((den,Q,Hx))
                    Whead=[]
                    for rw,ry,rz,rx in zip(Ww,Wy,Wz,Wx):
                        ay=ps(product((Hx,Ey,ry)),iv(hy))
                        az=ps(product((Hx,Ez,rz)),iv(hz))
                        ax=ps(mul(den,rx),Qw)
                        Whead.append(remainder(ap(mul(B0,rw),neg(mul(Hw,ap(ap(ay,az),ax))))))
                    def At(x):
                        return ap(ps(A0,plus(wx,sc(x,-1))),mul(A1,[sc(x,-1),one]))
                    for t in gs:
                        tx=s(t)
                        T0=W(tx)
                        pt=[remainder(ev(f,tx)) for f in models]
                        head.extend((check(At(tx)),check(*T0),check(det([pt,c,Whead,T0],product))))
                        for u in gs:
                            if u!=t:
                                ux=s(u)
                                cross=next_cross(pt,c,Whead,T0,W(ux),neg(At(ux)),s(u-t),product)
                                cut.append(check(cross))
            counts=(25,0,5,150,200) if is_ap else (20,4,0,135,180)
            rows.append(tuple(prod_nonzero(A,k) for A,k in zip((low,phase,paid,head,cut),counts)))
        receipts.append(rows)
    print("Binary one dirty, one h-visible Gaussian, nonzero Kj pools: AP and STAR at p2203")
    print("Early h=0, STAR phase, AP cleared-denominator, sixth and seventh:",
          receipts)


def _binary_distinct_monic_arithmetic(K,anchor,degree):
    s,_,_,_,_,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,_=binary_distinct_polynomials(K)
    anchor=trim(anchor)
    assert len(anchor)==degree+1 and nm(anchor[-1])
    def divmod_(A,B):
        A,B=trim(A),trim(B)
        C=[[]]*max(0,len(A)-len(B)+1)
        v=iv(B[-1])
        while len(A)>=len(B):
            i=len(A)-len(B)
            C[i]=times(A[-1],v)
            A=trim(ap(A,neg([[]]*i+ps(B,C[i]))))
        return trim(C),A
    def rem(A):
        return divmod_(A,anchor)[1]
    def mul(A,B):
        return rem(pm(A,B))
    def ev(F,x):
        r=[]
        for f in reversed(F):
            r=ap([f],mul(r,x))
        return r
    def inverse(A):
        L,R=anchor,rem(A)
        B,C=[],[s(1)]
        while R:
            q0,r0=divmod_(L,R)
            L,R=R,r0
            B,C=C,ap(B,neg(mul(C,q0)))
        assert len(L)==1
        return rem(ps(B,iv(L[0])))
    return rem,mul,ev,inverse


def three_distinct_three_early_binary_one_dirty_two_visible():
    place(2621,(218,957,1311,1665,2404))
    K=sqrt2_exact_coefficients()
    s,_,_,_,_,iv,*_=K
    raw,box,plus,times,sc,nm,ap,ps,neg,pm,pe,strict,strip,trim,ideal,interp,_=binary_distinct_polynomials(K)
    one=s(1)
    results=[]
    for is_ap in (True,False):
        if is_ap:
            y,z,hy,hz,Q,U,b,m0,m2,B,_=zero_kappa_ap_models(K)
            V=trim(strip(ap(pm(B,m0),neg(ps(m2,b))),(y,z)))
            assert len(V)==3 and nm(V[-1])
        else:
            y,z,hy,hz=(2,1),(2,q(-1)),(half,half),(half,q(-half))
            Q=[s(2),s(-4),one]
            U=ps(Q,s(-half)); m0=strict(U); m2=strict(m0); b=s(4*inv(3))
        XQ=[[]]+Q
        mXQ,mQ=strict(XQ),strict(Q)
        rows=[]
        for ga in nodes:
            Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
            ratios=[times(pe(Pg,x),iv(h)) for x,h in ((y,hy),(z,hz))]
            exterior_line=interp((y,z),ratios)
            gs=[q(x*inv(ga)) for x in nodes]
            paid,silent,visible,seventh=[],[],[],[]
            for w in gs:
                wx=s(w)
                for t in gs:
                    if t==w:
                        continue
                    tx=s(t)
                    D=interp((y,z,tx),ratios+[[]])
                    Dw=pe(D,wx)
                    assert nm(Dw)
                    branches=range(2 if is_ap else 1 if w==1 else 3)
                    for branch in branches:
                        roles=(y,z,wx,tx)
                        if is_ap:
                            x=[[],one]
                            carry=ps([plus(V[1],times(V[2],wx)),V[2]],U[2])
                            if branch==0:
                                v=[[],one]
                                den=ap([times(U[2],pe(B,wx))],neg(pm([s(w-2),s(-1)],V)))
                                Ap=ap([times(U[2],pe(B,wx))],ps([s(w-2),s(-1)],sc(pe(V,wx),-1)))
                                paid.append(ideal(den,3,carry))
                                n0=ps(pm(carry,[sc(wx,-1),one]),pe(Q,wx))
                                h_x=ps(m0,iv(b)); j_x=neg(U)
                                Hx,Jx=pm(den,h_x),pm(den,j_x)
                                Hw=ps(ap(ps(den,pe(m0,wx)),n0),iv(b))
                                Jw=ps(Ap,sc(pe(U,wx),-1))
                                F=ap(ps(pm(pm([sc(tx,-1),one],j_x),Hw),Dw),
                                     ps(pm(Jw,ap(Pg,neg(pm(h_x,D)))),s(w-t)))
                            else:
                                v=[wx]
                                den=ap(ps(B,U[2]),ps([s(w+2),s(-1)],pe(V,wx)))
                                paid.append(ideal(den,1,carry))
                                n0=neg(pm(carry,pm(Q,[sc(wx,-1),one])))
                                Hx=ps(ap(pm(den,m0),n0),iv(b))
                                Jx=neg(ap(pm(den,U),pm([s(-w-2),one],n0)))
                                hw=times(pe(m0,wx),iv(b)); jw=sc(pe(U,wx),-1)
                                Hw, Jw=ps(den,hw),ps(den,jw)
                                F=ap(ps(pm([sc(tx,-1),one],Jx),times(hw,Dw)),
                                     ps(ap(pm(den,Pg),neg(pm(Hx,D))),sc(jw,w-t)))
                            anchor,degree=strip(F,roles),2
                        elif branch==0:
                            x=v=[[],one]
                            den=[one]; carry=[]
                            Hx=ps(m0,iv(b)); Jx=ps(U,s(-half))
                            Hw=[times(pe(m0,wx),iv(b))]; Jw=[sc(pe(U,wx),-half)]
                            F=ap(ps(pm(pm([sc(tx,-1),one],Jx),Hw),Dw),
                                 ps(pm(Jw,ap(Pg,neg(pm(Hx,D)))),s(w-t)))
                            anchor,degree=strip(F,roles),1
                        else:
                            xo=s((2*w+1)*inv(3) if branch==1 else (3*w-1)*half)
                            vv,ww=(xo,wx) if branch==1 else (wx,xo)
                            x,v=[xo],[vv]
                            den=[one]
                            carry=[[],sc(iv(raw(times(pe(Q,ww),plus(ww,sc(vv,-1))))),-1)]
                            hv,jv=times(pe(m0,vv),iv(b)),sc(pe(U,vv),-half)
                            H5=ps([pe(m0,ww),one],iv(b))
                            J5=[sc(pe(U,ww),-half),sc(plus(ww,sc(vv,-1)), -half)]
                            J5[1]=plus(J5[1],one)
                            Hx,Jx,Hw,Jw=([hv],[jv],H5,J5) if branch==1 else (H5,J5,[hv],[jv])
                            anchor=ap(ps(pm(Jx,Hw),times(plus(xo,sc(tx,-1)),Dw)),
                                      ps(pm(Jw,ap([pe(Pg,xo)],neg(ps(Hx,pe(D,xo))))),s(w-t)))
                            degree=1
                        rem,mul,ev,inverse=_binary_distinct_monic_arithmetic(K,anchor,degree)
                        def model(F,G,H,r):
                            return ap(neg(mul(den,ev(F,r))),mul(carry,ap(ev(G,r),neg(mul(v,ev(H,r))))))
                        p0=lambda r:model(m0,XQ,Q,r)
                        R0=lambda r:model(m2,mXQ,mQ,r)
                        for u in gs:
                            silent.append(ideal(anchor,degree,R0([s(u)])))
                        den_i=inverse(den)
                        hx,hw,jx,jw=[mul(f,den_i) for f in (Hx,Hw,Jx,Jw)]
                        dx=ap(ev(Pg,x),neg(mul(hx,ev(exterior_line,x))))
                        dw=ps(hw,sc(pe(exterior_line,wx),-1))
                        qw=ps(hw,pe(Q,wx))
                        qx=mul(hx,ev(Q,x))
                        det=ap(mul(qw,dx),neg(mul(qx,dw)))
                        det_i=inverse(det)
                        def fit_line(fy,fz,r):
                            ay=ps(ap(r,[sc(z,-1)]),iv(plus(y,sc(z,-1))))
                            az=ps(ap(r,[sc(y,-1)]),iv(plus(z,sc(y,-1))))
                            return ap(mul(ps(fy,iv(hy)),ay),mul(ps(fz,iv(hz)),az))
                        def fit_at_t(fy,fz,fw,fx):
                            rw=ap(fw,neg(mul(hw,fit_line(fy,fz,[wx]))))
                            rx=ap(fx,neg(mul(hx,fit_line(fy,fz,x))))
                            A=mul(ap(mul(dx,rw),neg(mul(dw,rx))),det_i)
                            c=mul(ap(mul(qw,rx),neg(mul(qx,rw))),det_i)
                            return ap(fit_line(fy,fz,[tx]),ap(ps(A,pe(Q,tx)),ps(c,sc(pe(exterior_line,tx),-1))))
                        jratio=fit_at_t([],[],jw,jx)
                        Ry,Rz=neg(R0([y])),neg(R0([z]))
                        hv,jv=(hw,jw) if v==[wx] else (hx,jx)
                        e=mul(neg(ap(R0(v),mul(hv,fit_line(Ry,Rz,v)))),inverse(jv))
                        coeff=ap(fit_line(Ry,Rz,[tx]),mul(e,jratio))
                        ht=mul(neg(R0([tx])),inverse(coeff))
                        phi=ap(p0([tx]),ps(mul(den,ht),b))
                        visible.append(ideal(anchor,degree,phi))
                        shift=lambda f:strict(pm([sc(tx,-1),one],f))
                        # Third strict probe: use the genuine pure quartic first-five null.
                        old=pm(Q,[sc(wx,-1),one])
                        P4=lambda F,r:ap(ev(F([[]]+old),r),neg(mul(x,ev(F(old),r))))
                        read0=P4(lambda f:f,[tx])
                        W1=lambda r:model(strict(m2),strict(mXQ),strict(mQ),r)
                        W2=lambda r:model(shift(m0),shift(XQ),shift(Q),r)
                        W3=lambda r:ap(mul(phi,P4(strict,r)),neg(mul(read0,R0(r))))
                        fits=[(W,ap(W([tx]),mul(ht,fit_at_t(neg(W([y])),neg(W([z])),neg(W([wx])),neg(W(x))))))
                              for W in (W1,W2,W3)]
                        for u in gs:
                            r=[s(u)]
                            M0=ap(neg(p0(r)),ps(R0(r),s(u-t-2)))
                            comps=[ap(mul(phi,W(r)),mul(Wt,M0)) for W,Wt in fits]
                            seventh.append(ideal(anchor,degree,*comps))
            sizes=(40,200,40,200) if is_ap else (0,260,52,260)
            rows.append(tuple(prod_nonzero(A,k) for A,k in zip((paid,silent,visible,seventh),sizes)))
        results.append(rows)
    print("Binary one dirty, two h-visible Gaussians: AP and STAR at p2621")
    print("AP denominator, zero-h sixth, h-bearing sixth, all fifth-grade seventh crosses:",results)


def three_distinct_three_early_binary_two_dirty():
    three_distinct_three_early_binary_two_dirty_carriers()
    three_distinct_three_early_binary_two_dirty_high_kj()


def three_distinct_binary_one_dirty():
    three_distinct_binary_two_visible()
    three_distinct_binary_one_visible()


def three_distinct_zero_kappa_nonbinary_star():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,*_=K
    zero=s(0)
    def raw(x):
        return x if x else zero
    def box(x):
        return x if x!=zero else []
    def plus(x,y):
        return box(a(raw(x),raw(y)))
    def times(x,y):
        return box(m(raw(x),raw(y)))
    def sc(x,q0):
        return box(m(raw(x),s(q0)))
    def norm0(x):
        return n(raw(x))
    arith=(plus,times,sc,norm0,[s(1),(0,1)],raw)
    ap,ps,neg,pm,pe,strict,strip,syl=ap_distinct_outer_polynomials(arith)
    y,z,one=(2,1),(2,q(-1)),s(1)
    roles=y,z,one
    heights=(half,half),(half,q(-half)),s(-5*inv(16))
    def interp(values):
        ans=[]
        for x,value in zip(roles,values):
            P1,c=[one],one
            for t in roles:
                if x!=t:
                    P1=pm(P1,[sc(t,-1),one])
                    c=times(c,plus(x,sc(t,-1)))
            ans=ap(ans,ps(P1,times(value,iv(raw(c)))))
        return ans
    T=pm([s(2),s(-4),one],[s(-1),one])
    R,R1=strict(T),strict([[]]+T)
    B=[s(-10*inv(3)),s(2)]
    guard=norm0(pe(R,s(5*inv(3))))
    assert guard and not pe(B,s(5*inv(3)))
    A0=interp([times(sc(pe(R1,x),-1),iv(h)) for x,h in zip(roles,heights)])
    A1=interp([times(pe(R,x),iv(h)) for x,h in zip(roles,heights)])
    num=strip(ap(pm(B,ap(R1,neg([[]]+R))),neg(pm(R,ap(A0,[[]]+A1)))),roles)
    receipt=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        Pg=[box(s(c*ga**i)) for i,c in enumerate(P)]
        U=interp([times(pe(Pg,x),iv(h)) for x,h in zip(roles,heights)])
        hull=strip(ap(pm(B,Pg),pm(R,U)),roles)
        assert len(hull)==4 and norm0(hull[-1])
        repeat,fresh=[],[]
        for t in gs:
            v=s(t)
            if t==1:
                L=ap(pm(B,[pe(A0,v),pe(A1,v)]),ps(pm(num,[s(-1),s(-1)]),pe(B,v)))
            else:
                Ms=[plus(sc(pe(R,v),t-2),sc(pe(T,v),-1)),sc(pe(R,v),-1)]
                L=ap(pm(B,[pe(R1,v),sc(pe(R,v),-1)]),pm(num,Ms))
            (repeat if t==1 else fresh).append(syl(hull,L,3,5))
        receipt.append((norm0(hull[-1]),prod_nonzero(repeat,1),prod_nonzero(fresh,4)))
    assert len(receipt)==5
    print("Width15 three distinct outsiders, two early, nonbinary zero-kappa STAR: p211")
    print("B1-root payment, then 5 hull leads / 5 repeat / 20 fresh seventh:",guard,receipt)


def ap_three_distinct_two_early_both_late(*,historical=False):
    place(10079,(613,2326,5040,7754,9467))
    regular,clean_fourth,clean_fifth,both_clean=[],[],[],[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,U,m,gs,*_=data
        regular.append(ap_distinct_regular_live_cuts(data,ga,historical=historical))
        p0=[[q(-U[j-1]) if j else 0,(U+[0])[j]] for j in range(4)]
        clean_fourth.append(prod_nonzero([norm(twice_probe(p0,s),m) for s in gs],5))
        Q,_,f=late_ap_clean_fifth_model(data)
        unit=norm(m,Q)
        assert unit
        def red(a):
            return divrem(a,Q)[1]
        arith=(lambda a,b:red(add(a,b)),lambda a,b:red(mul(a,b)) if a and b else [],
               lambda a,s:red(scale(a,s)),lambda a:norm(a,Q),
               [[0]*i+[1] for i in range(4)],lambda a:(a+[0]*4)[:4])
        Pg=[[q(c*ga**i)] if q(c*ga**i) else [] for i,c in enumerate(P)]
        cuts=ap_distinct_clean_sixth_cuts(arith,[red(c) for c in f],Pg,([0,1],),gs)
        clean_fifth.append((unit,)+cuts)
    def nested(arith,f,Pg,roots,gs,pair):
        both_clean.append(ap_distinct_clean_sixth_cuts(arith,f,Pg,roots,gs,pair))
    ap_both_late_clean_clean(nested)
    assert len(regular)==len(clean_fourth)==len(clean_fifth)==len(both_clean)==4
    print("Width15 exactly three distinct outsiders, exactly two early in rows 4 and 5: p10079")
    print("80 regular degree-2/6 Sylvesters (old-factor coprime, graph, hull lead, cross):",regular)
    print("20 clean-fourth twice-strict probes:",clean_fourth)
    print("20 clean-fifth degree-3/5 Sylvesters (graph, hull, both leads, cross):",clean_fifth)
    print("20 both-clean degree-3/4 Sylvesters (contrast, first read, both leads, cross):",both_clean)


def ap_both_late_clean_clean(consume=None):
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,U,m,gs,_,_,B,T,eta,_,_,_,_,_,_,_=data
        unit,red,plus,mul_w,sc,nm=ap_clean_pair_algebra(data)
        def scalar(t):
            return [[q(t)]] if q(t) else []
        def W(A):
            return red([[a] for a in A])
        def evaluate(A,z):
            out=[]
            for a in reversed(A):
                out=plus(mul_w(out,z),a)
            return out
        def strict(A):
            B=[[]]+[sc(a,inv(j+1)) for j,a in enumerate(A)]
            return [plus(a,sc(b,-1)) for a,b in zip(B,A+[[]])]
        def product_x(A,t):
            return [plus(a,sc(b,-t)) for a,b in zip([[]]+A,A+[[]])]
        v,w=[[0,1]],[[],[1]]
        tw,uw=W(T),W(U)
        ac=mul_w([scale(B,inv(eta))],uw)
        b=plus(tw,ac)
        c=plus(sc(mul_w(v,tw),-1),sc(mul_w(w,ac),-1))
        r=sc(mul_w(uw,plus(w,sc(v,-1))),-1)
        f=[plus(plus(sc(b,U[j-1] if j else 0),sc(c,(U+[0])[j])),sc(r,T[j]))
           for j in range(4)]
        mf=strict(f)
        mv=evaluate(mf,v)
        G=[scalar(a*ga**j) for j,a in enumerate(P)]
        Pv,Pw=evaluate(G,v),evaluate(G,w)
        Jv=[U]
        Jw=plus(uw,mul_w(plus(plus(v,scalar(2)),sc(w,-1)),W(m)))
        C0=plus(mul_w(Pv,Jw),sc(mul_w(Pw,Jv),-1))
        def contrast(s):
            return plus(mul_w(mul_w(Pv,Jw),plus(w,scalar(-s))),
                        sc(mul_w(mul_w(Pw,Jv),plus(v,scalar(-s))),-1))
        if consume is not None:
            assert unit and nm(C0) and nm(mv)
            basis=[red([[]]*j+[[0]*i+[1]]) for j in range(3) for i in range(3)]
            def flatten(a):
                return [(c+[0,0,0])[k] for c in (a+[[],[],[]])[:3] for k in range(3)]
            consume((plus,mul_w,sc,nm,basis,flatten),f,G,(v,w),gs,(Jv,Jw))
            continue
        first,second,exterior,shifted,affine=[],[],[],[],[]
        for s in gs:
            ms=evaluate(mf,scalar(s))
            first.append(nm(ms))
            second.append(nm(evaluate(strict(mf),scalar(s))))
            exterior.append(nm(contrast(s)))
            shifted_model=strict(product_x(f,s))
            p1=[sc(mul_w(v,w),-s),
                plus(mul_w(v,w),sc(plus(v,w),s)),
                sc(plus(plus(v,w),scalar(s)),-1),scalar(1)]
            p2=[[]]+p1
            g1,g2=strict(p1),strict(p2)
            for t in gs:
                if t==s:
                    continue
                shifted.append(nm(evaluate(shifted_model,scalar(t))))
                Ct=contrast(t)
                def row(gi):
                    E=plus(mul_w(Pw,evaluate(gi,v)),sc(mul_w(Pv,evaluate(gi,w)),-1))
                    L=plus(sc(mul_w(mul_w(Ct,mv),evaluate(gi,scalar(s))),-1),
                           sc(mul_w(mul_w(Jv,ms),E),t-s))
                    return evaluate(gi,scalar(t)),L
                a,b=row(g1)
                c,d=row(g2)
                affine.append(nm(plus(mul_w(a,d),sc(mul_w(b,c),-1))))
        guards=[unit,nm(C0),nm(mv)]
        assert all(guards)
        receipt.append(tuple(guards)+tuple(prod_nonzero(z,n) for z,n in
                                          ((first,5),(second,5),(exterior,5),
                                           (shifted,20),(affine,20))))
    if consume is not None:
        return
    assert len(receipt)==4
    print("Width15 both-late AP, both outsiders clean: degree-nine nested norms at p10079")
    print("4 graph/4 outside/4 first-pay guards, 20/20/20/80/80 exact probes")
    print("Exact Gaussian-diagonal products:",receipt)


def reflected_fifth_e5_frame_cuts(frame):
    # The raw dead repeated read uses the same affine slope as the live read.
    _,_,L4,x4,g4,x3,_,V,h,d,xx=frame
    E=solve(V,x3)
    repeat,fresh=[],[]
    for w in xx:
        if w in x4:
            k=x4.index(w)
            coeffs=(0,1,d(w),q(h(w)-1))
            ratio=q((dot(L4[k],x3)-w**4*inv(4))*inv(g4[k]))
            repeat.append(q(dot(coeffs,E)-ratio))
        else:
            coeffs=(q(w-1),q(w*w*half-w),q(w**3*inv(3)-w*w),0)
            fresh.append(q(w**3-w**4*inv(4)+dot(coeffs,E)))
    return repeat,fresh


def gauss_suffix_e5_invariance_cuts():
    # Reverse e=L x^3-x^4/4 on the five-row physical boundary.
    repeat,fresh=[],[]
    for ga in nodes:
        if ga==half:
            continue
        for frame in fourth_frames((ga,half,q(1-ga)),True):
            r,f=reflected_fifth_e5_frame_cuts(frame)
            repeat.extend(r)
            fresh.extend(f)
    return prod_nonzero(repeat,32),prod_nonzero(fresh,8)


def double_single_zero_kappa_live_alpha():
    place(2617,(41,1098,1309,1520,2577))
    root=707
    assert q(root*root)==2
    alphas=[q(a+b*r) for a,b in ((2,1),(3,2)) for r in (root,-root)]
    assert len(set(alphas))==4
    repeat,fresh=[],[]
    for ga in nodes:
        if ga==half:
            continue
        head=(ga,half,q(1-ga))
        for alpha in alphas:
            # alpha is the original normalized clock; reflect in physical units.
            v=q(inv(ga)-alpha)
            frames=list(fourth_frames(head,True,fourth_mesh=[v]))
            assert len(frames)==1 and v not in frames[0][-1]
            r,f=reflected_fifth_e5_frame_cuts(frames[0])
            assert len(r)==3 and len(f)==2
            repeat.extend(r)
            fresh.extend(f)
    print("Width15 zero-kappa double/single live alpha at row12: p2617")
    print("48 repeated and 32 new actual reflected fifth e guards:",
          (prod_nonzero(repeat,48),prod_nonzero(fresh,32)))


def zero_kappa_star_binary_one_dirty():
    place(211,(55,82,106,130,157))
    terminal=gauss_suffix_e5_invariance_cuts()
    Q=[2,-4,1]
    U=scale(Q,-half)
    m=mu(U)
    jet=mu(m)
    third,row6=[],[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        G=[q(c*ga**i) for i,c in enumerate(P)]
        _,B=divrem(mul([-6,2],G),Q)
        assert len(B)<=2
        J={t:q(-2*ev(U,t)*inv(q(3*ev(m,t)))) for t in gs}
        row6.extend(q(ev(jet,t)) for t in gs)
        for i,v in enumerate(gs):
            for w in gs[:i]:
                qv,qw=q(ev(Q,v)),q(ev(Q,w))
                bv,bw=q(ev(B,v)),q(ev(B,w))
                for u in gs:
                    if u in (v,w):
                        continue
                    qu,bu=q(ev(Q,u)),q(ev(B,u))
                    third.append(q(J[v]*(v-u)*(qu*bw-bu*qw)
                                   +J[w]*(w-u)*(qv*bu-bv*qu)))
    print("Width15 binary zero-kappa STAR, one dirty: p211")
    print("32/8 actual reflected fifth e tests:",terminal)
    print("150 three-visible rank and 25 true sixth tests:",
          (prod_nonzero(third,150),prod_nonzero(row6,25)))


def u_add(a,b):
    return [add(x,y) for x,y in zip(a+[[]]*max(0,len(b)-len(a)),
                                   b+[[]]*max(0,len(a)-len(b)))]

def u_scale(a,b):
    return [mul(x,b) for x in a]

def u_sub(a,b):
    return u_add(a,u_scale(b,[-1]))

def u_mul(a,b):
    c=[[] for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=add(c[i+j],mul(x,y))
    return c

def u_mu(a):
    return u_sub([[]]+[scale(c,inv(j+1)) for j,c in enumerate(a)],a)

def u_eval(a,x):
    y=[]
    for c in reversed(a):
        y=add(mul(y,x),c)
    return y

def u_trim(a):
    a=a[:]
    while a and not a[-1]:
        a.pop()
    return a

def u_quotient(a,b):
    a,b=u_trim(a),u_trim(b)
    assert b[-1]==[1]
    out=[[]]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b)
        out[k]=a[-1]
        a=u_trim(u_sub(a,[[]]*k+u_scale(b,a[-1])))
    assert not a
    return out

def ap_early_u_frame(exact_first_reads=False):
    H,k,D,W=[-2,1,4,-1],[1,2,-1],[2,3,-12,4],[-2,5,-4,1]
    e=scale([0,0,0]+W,-1)
    d0,m0,tau=mul(k,D),mul(H,k),[-2,3]
    old=([1],[1,1],[1,2])
    T=[[1]]
    for x in old:
        T=u_mul(T,[scale(x,-1),[1]])
    U=u_add(u_scale([[-1],[2],[-inv(2)]],H),
            u_scale(u_mul([[-1],[1]],[scale(old[1],-1),[1]]),tau))
    m=u_mu(U)
    dn=[scale(sub(k,[1]),2),scale(add(k,[1]),2)]
    B=u_sub(u_sub(u_scale([[-1],[1]],scale(H,3)),[scale(mul(k,U[1]),3)]),
            u_scale(dn,U[2]))
    assert u_trim(u_sub(u_sub(u_scale(m,scale(m0,3)),u_mul(B,U)),u_scale(T,e)))==[]
    Pe=[scale(d0,3*inv(2)),[6,15,-27,-31,26,-4],scale([6,9,-24,-19,20,-4],inv(2))]
    Pf=[d0,[4,8,-21,-11,17,-4],scale(mul(k,tau),-1)]
    def unshift(P):
        return u_add([P[0]],u_add(u_scale([[-1],[1]],P[1]),u_scale([[1],[-2],[1]],P[2])))
    Pe,Pf=unshift(Pe),unshift(Pf)
    if exact_first_reads:
        t0=scale([0]+tau,2)
        L=((H,[],[]),( [0]+H,H,[]),(sub(scale([0]+H,2),t0),t0,H))
        g=[u_eval(U,x) for x in old]
        xg=[mul(x,b) for x,b in zip(old,g)]
        x3=[mul(x,mul(x,x)) for x in old]
        def act(row,col):
            y=[]
            for a,b in zip(row,col):y=add(y,mul(a,b))
            return y
        for j,x in enumerate(old):
            E=sub(act(L[j],x3),scale(mul(H,mul(x,x3[j])),inv(4)))
            F=act(L[j],xg)
            assert mul(g[j],u_eval(Pe,x))==mul(d0,E)
            assert mul(mul(H,g[j]),u_eval(Pf,x))==mul(d0,F)
    Se=u_trim(u_sub([[],[],[],[1]],T))
    Sf=u_trim(u_sub([[]]+U,u_scale(T,U[2])))
    E0=u_scale(u_mu(T),[-1])
    F0=u_mu(Sf)
    d3=scale(d0,3)
    h3=mul(H,d3)
    Ce=u_sub(u_add([mul(d3,Se[1])],u_scale(dn,mul(D,Se[2]))),u_scale(Pe,[3]))
    Cf=u_sub(u_add([mul(d3,Sf[1]),h3],u_scale(dn,mul(D,Sf[2]))),u_scale(Pf,scale(H,3)))
    Ze=u_quotient(u_add(u_scale(E0,h3),u_mul(U,Ce)),T)
    Zf=u_quotient(u_add(u_scale(F0,h3),u_mul(U,Cf)),T)
    e2=u_quotient(u_scale(u_add(u_mul(m,Ce),u_mul(u_scale(B,D),E0)),[3]),T)
    f2=u_quotient(u_scale(u_add(u_mul(m,Cf),u_mul(u_scale(B,D),F0)),[3]),T)
    return H,k,D,W,e,U,T,m,B,Ce,Cf,Ze,Zf,e2,f2

def ap_early_univariate(data,v,w,F):
    H,k,D,W,e,U,T,m,B,Ce,Cf,Ze,Zf,e2,f2=data
    V,W0=[v],[w]
    r0,r1,hh=F(U),F([[]]+U),F(T)
    bv,mv=u_eval(B,V),u_eval(m,V)
    R=sub(r1,scale(r0,v))
    d=add(scale(mul(e,hh),w-v),mul(bv,sub(scale(r0,w),r1)))
    C=add(mul(e,hh),add(mul(B[0],r0),mul(B[1],r1)))
    S=sub(mul(u_eval(U,W0),d),mul(mul(e,u_eval(T,W0)),R))
    def commit(c,z,gg,t0,factor):
        A=sub(mul(u_eval(z,W0),mul(d,d)),mul(mul(mul(e,R),u_eval(c,W0)),d))
        A=sub(A,scale(mul(mul(mul(t0,C),d),D),w-v))
        A=add(scale(mul(mv,A),3),mul(mul(mul(bv,u_eval(gg,V)),R),S))
        Q,rem=divrem(A,factor)
        assert not rem
        return add(Q,[])
    kH=mul(k,H)
    E=commit(Ce,Ze,e2,bv,kH)
    F0=commit(Cf,Zf,f2,add(scale(e,v),mul(U[2],bv)),mul(kH,mul(H,W)))
    return E,F0,d,R

def ap_early_exact_degree_identities():
    global q,inv
    qr,ir=q,inv
    q=lambda a:a
    inv=lambda a:Fraction(1,a)
    cap=(22,19,8,3)
    try:
        data=ap_early_u_frame(True)
        tested=0
        for v in range(2,9):
            for w in range(9,13):
                for j in range(4):
                    for i in range(j+1):
                        def phi(a):
                            def coeff(k):return a[k] if k<len(a) else []
                            return coeff(i) if i==j else add(coeff(i),coeff(j))
                        o=ap_early_univariate(data,v,w,phi)
                        assert all(len(c)<=d+1 for c,d in zip(o,cap))
                        tested+=1
        assert tested==280
    finally:
        q,inv=qr,ir

def _ap_three_early_fixed_fourth_model(data,v,s):
    # All polynomial coefficients below except the fixed roles are in the free spacing u.
    H,k,D,_,e,U,T,m,B,*_=data
    phi=lambda A:u_eval(u_mu(A),[s])
    R0,R1,Ht=phi(U),phi([[]]+U),phi(T)
    R=sub(R1,scale(R0,v))
    Bv,Mv=u_eval(B,[v]),u_eval(m,[v])
    L=add(mul(e,Ht),mul(Bv,R0))
    ell=[add(mul(Bv,R),scale(L,v)),scale(L,-1)]
    pn=u_sub(u_scale(T,scale(mul(e,R),-1)),u_mul(ell,U))
    assert not phi(pn)  # the true scalar model has the negative defect term
    def strip(F,G):
        P,r=divrem(F,G)
        assert not r
        return P
    y,z=[1,1],[1,2]
    old=(([v],R),([1],strip(u_eval(ell,[1]),k)),
         (y,u_eval(ell,y)),(z,strip(u_eval(ell,z),H)))
    guard=[1]
    for C in (k,k,D,D,[0]*9+[1],[-1,1],[-1,1],[-2,1],Mv,Mv):
        guard=mul(guard,C)
    return phi,pn,ell,old,guard


def _ap_w_padded_resultant(E,F,pm=mul,ps=sub):
    h=ps(pm(E[2],F[0]),pm(F[2],E[0]))
    j=ps(pm(E[2],F[1]),pm(F[2],E[1]))
    k=ps(pm(E[1],F[0]),pm(F[1],E[0]))
    return ps(pm(h,h),pm(j,k))


def _ap_three_early_fixed_fourth_exact():
    # Exact characteristic-zero degree and factor checks before finite-place arithmetic.
    # All noncentral Gaussian diagonals are conjugate; each v,s is enumerated at one.
    from sympy import Poly, QQ, Symbol, sqrt
    from sympy.polys.rings import ring
    global q,inv
    qa,ia=q,inv
    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        data=ap_early_u_frame(True)
        t=Symbol("t")
        assert Poly(63*t**4-70*t*t+15,t,domain=QQ).is_irreducible
        ta=sqrt((35+2*sqrt(70))/63)
        tb=sqrt((35-2*sqrt(70))/63)
        K=QQ.algebraic_field(ta,tb)
        ta,tb=K.convert(ta),K.convert(tb)
        gs=tuple((K.one+x)/(K.one+ta) for x in (ta,-ta,tb,-tb,K.zero))
        A,ww=ring("w",K)
        U,u=ring("u",K)
        q=lambda a:A(a)
        def inv(a):
            f=A(a)
            assert f.degree(ww)==0
            return A(K.one/f.LC)
        def exact_u(coeffs):
            return U.from_dict({(i,):A(x).LC for i,x in enumerate(coeffs) if x})
        def lower(E,v):
            coeffs=[A(x).exquo(ww-v) for x in E]
            assert all(x.degree(ww)<=2 for x in coeffs)
            return [U.from_dict({(i,):x[(j,)] for i,x in enumerate(coeffs) if (j,) in x})
                    for j in range(3)]
        checks=0
        for v in gs[1:]:
            for s in gs:
                vv,ss=A(v),A(s)
                phi,_,_,old,guard=_ap_three_early_fixed_fourth_model(data,vv,ss)
                e,f,_,_=ap_early_univariate(data,vv,ww,phi)
                E,F=lower(e,vv),lower(f,vv)
                res=_ap_w_padded_resultant(E,F,lambda a,b:a*b,lambda a,b:a-b)
                assert res.degree(u)==78
                retained=res.exquo(exact_u(guard))
                assert retained.degree(u)==50
                for (a,fac),degree in zip(old,(3,6,9,6)):
                    a,fac=exact_u(a),exact_u(fac)
                    assert fac.degree(u)==degree
                    for P in (E,F):
                        assert not (P[0]+a*P[1]+a*a*P[2]).rem(fac)
                    retained=retained.exquo(fac)
                assert retained.degree(u)==26
                checks+=1
        assert checks==20
    finally:
        q,inv=qa,ia


def _ap_one_clean_exterior_probe_bank(x,a,U,T,w,gs,dirty,strict,at,unit):
    # a is the sole clean exterior, T the cubic of the three old dirty labels.
    Q=(a-x)*U
    MQ=strict(Q)
    if dirty:
        first,wide=[],[]
        for s in gs:
            first.append(unit(at(MQ,s)))
            B=strict((x-s)*Q)
            for t in gs:
                if t!=s:
                    wide.append(unit(at(B,t)))
        return first,wide
    from itertools import permutations
    def det3(B):
        return sum(((-1)**sum(l[i]>l[j] for i in range(3) for j in range(i+1,3))*
                    B[0][l[0]]*B[1][l[1]]*B[2][l[2]] for l in permutations(range(3))),0)
    UA,UW=at(U,a),at(U,w)
    L=-(w-x)*at(T,a)*UW-(x-a)*at(T,w)*UA
    p=-(w-a)*UA*UW*T-L*U
    assert not at(p,a) and not at(p,w)
    H=strict(p)
    Hw=at(H,w)
    D=(x-w)*(x-a)
    P=[D,D*x,D*x*x]
    F=list(map(strict,P))
    Fw=[at(f,w) for f in F]
    entrance,rank4,head,dense=[unit(at(MQ,w))],[],[unit(Hw)],[]
    for s in gs:
        if s==w:
            continue
        rank4.append(unit(at(strict((x-w)*Q),s)))
        Hs=at(H,s)
        head.append(unit(Hs))
        As=[at(f,s) for f in P]
        Fs=[at(f,s) for f in F]
        for t in gs:
            if t in (w,s):
                continue
            B=[(s-t)*Hs*a+(t-w)*Hw*b for a,b in zip(Fw,Fs)]
            dense.append(unit(det3([As,B,[at(f,t) for f in F]])))
    return entrance,rank4,head,dense



def ap_three_early_exterior_clean_fourth():
    from sympy import GF, QQ
    from sympy.polys.rings import ring
    global q,inv

    def old_exact():
        global q,inv
        qa,ia=q,inv
        try:
            q=lambda a:a
            inv=lambda a:Fraction(1,a)
            _,_,D,W,e,U,T,m,B,_,_,Z,*_=ap_early_u_frame(True)
            A,v,u,w=ring("v,u,w",QQ)
            def read(P,x):
                return sum((A.from_dict({(0,i,0):a for i,a in enumerate(row) if a})*x**j
                            for j,row in enumerate(P)),A.zero)
            Uv,Uw,Tv,Tw,Mv,Mw=[read(F,x) for F in (U,T,m) for x in (v,w)]
            E0=u_scale(u_mu(T),[-1])
            Ev,Ew=read(E0,v),read(E0,w)
            d,eta=read([D],v),read([e],v)
            E=Uv*(read(Z,w)-d*read(B,v))+d*eta*(w-v-2)*Ev
            C=Uv*Ew+Mw*Tv+Ev*((w-v-2)*Mw-Uw)
            C=(C-(Tw-2*Ew)*Mv).exquo(v-w)
            assert (Mv.degree(v),E.degree(v),C.degree(v))==(3,5,4)
            R,uu,ww=ring("u,w",QQ)
            G=u**8*d*read([W],v)**2
            F=Mv.resultant(E)
            assert F.degree(uu)==48
            F=F.exquo(R.from_dict({(i,j):a for (k,i,j),a in G.items() if k==0}))
            J=Mv.resultant(C)
            assert (F.degree(uu),J.degree(uu))==(31,27)
            S,t=ring("u",QQ)
            J1=J.evaluate(ww,1).exquo(t-2)
            assert J1.degree(t)==26
            return ww,F,J,J1
        finally:
            q,inv=qa,ia

    ww,FOld,JOld,J1=old_exact()
    place(10079,(613,2326,5040,7754,9467))
    R,v,x,u=ring("v,x,u",GF(p))
    data=ap_early_u_frame()
    U,T,m=data[5:8]
    def lift(F,z):
        return sum((R.from_dict({(0,0,i):a for i,a in enumerate(row) if a})*z**j
                    for j,row in enumerate(F)),R.zero)
    U,T,M=lift(U,x),lift(T,x),lift(m,v)
    def strict(F):
        return R.from_dict({(i,j+1,k):a*inv(j+1) for (i,j,k),a in F.items()})-F
    def at(F,c):
        if c==v:
            return sum((a*v**(i+j)*u**k for (i,j,k),a in F.items()),R.zero)
        return R.from_dict({(i,0,j):a for (i,j),a in F.evaluate(x,c).items()})
    L,z=ring("u",GF(p))
    M=M.evaluate(x,0)
    W=L.from_dict({(i,):a for i,a in enumerate(data[3])})
    v0=M.ring.gens[0]
    assert M.degree(v0)==3 and L.from_dict({(i,):a for (j,i),a in M.items() if j==3})==W*inv(6)
    def scalar_res(F):
        return L.from_dict(dict(M.resultant(F.evaluate(x,0))))
    def reduce_old(F):
        terms={}
        for (j,),a in F.items():
            assert a.denominator%p
            terms[(j,)]=q(a.numerator*inv(a.denominator))
        return L.from_dict(terms)
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        leaders,cubic_units,first,wide,entrance,rank4,head,dense=[],[],[],[],[],[],[],[]
        for w in gs:
            if w!=1:
                A=reduce_old(FOld.evaluate(ww,w))
                assert A.degree(z)==31
                leaders.append(int(A.LC))
                cubic_units.append(int(A.resultant(W)))
                def unit(F):
                    return int(A.resultant(scalar_res(F).rem(A)))
                f,n=_ap_one_clean_exterior_probe_bank(x,v,U,T,w,gs,True,strict,at,unit)
                first+=f
                wide+=n
            A=reduce_old(J1 if w==1 else JOld.evaluate(ww,w))
            assert A.degree(z)==(26 if w==1 else 27)
            leaders.append(int(A.LC))
            cubic_units.append(int(A.resultant(W)))
            def unit(F):
                return int(A.resultant(scalar_res(F).rem(A)))
            e,a,h,d=_ap_one_clean_exterior_probe_bank(x,v,U,T,w,gs,False,strict,at,unit)
            entrance+=e
            rank4+=a
            head+=h
            dense+=d
        receipt.append(tuple(prod_nonzero(z,n) for z,n in zip(
            (leaders,cubic_units,first,wide,entrance,rank4,head,dense),(9,9,20,80,5,20,25,60))))
    assert len(receipt)==4
    print("Width15 three early distinct outsiders, AP clean exterior fourth")
    print("Exact old resultant degrees: dirty 48 to 31; clean 27/26")
    print("p10079: 36 old leaders and 36 cubic units; dirty 80/320 first/wide; clean 20/80/100/240 entrance/wide/head/dense")
    print("Exact products by noncentral diagonal:",receipt)


def ap_three_early_exterior_clean_third():
    from sympy import GF,QQ
    from sympy.polys.rings import ring
    global q,inv

    def forms():
        global q,inv
        qa,ia=q,inv
        try:
            q=lambda a:a
            inv=lambda a:Fraction(1,a)
            H,k,D,_,e,U0,T0,m0,B0,*_=ap_early_u_frame(True)
            R,v,x,u=ring("v,x,u",QQ)
            S,s=ring("u",QQ)
            Du=S.from_dict({(i,):c for i,c in enumerate(D)})
            def C(A):return R.from_dict({(0,0,i):a for i,a in enumerate(A) if a})
            def read(A,t):return sum((C(a)*t**j for j,a in enumerate(A)),R.zero)
            def red(F):return F.rem(C(D))
            def iv(A):
                B=S.from_dict({(i,):a for i,a in enumerate(A) if a})
                L,_,G=B.gcdex(Du)
                assert G==1
                return C([L.get((i,),0) for i in range(3)])
            def strip(F,a):
                ans=R.zero
                while F and F.degree(v)>0:
                    n=F.degree(v)-1
                    A=R.from_dict({(0,j,k):c for (i,j,k),c in F.items() if i==n+1})
                    ans+=A*v**n
                    F=red(F-A*v**n*(v-a))
                assert not F
                return ans
            def strict(F):
                return R.from_dict({(i,j+1,k):a/(j+1) for (i,j,k),a in F.items()})-F
            def at(F,t):
                return red(sum((a*v**i*t**j*u**k for (i,j,k),a in F.items()),R.zero))
            ih,ik,iu=iv(H),iv(k),iv([0,1])
            one=R.one
            y,z=1+u,1+2*u
            S=(x-1)*(x-y)
            Sz=at(S,z)
            U,B=red(read(U0,x)*ih),red(read(B0,x)*ih*ik/3)
            m,eta=red(read(m0,x)*ih),red(C(e)*ih*ih*ik/3)
            T=red(read(T0,x))
            assert not red(m-strict(U)) and not red(m-B*U-eta*T) and not at(U,z)
            e0=red(-strict(T))
            ez=at(e0,z)
            P1=red(2*at(e0,one)+(x-1)*iu*(2*ik*at(e0,y)-2*at(e0,one)))
            AS=red(2*(x+1+(x-1)*ik)/3-1-y)
            bv,mv,Ev,Av,mSv,Pv=[at(F,v) for F in (B,m,e0,AS,strict(S),P1)]
            V=red(bv*U+eta*(v-z)*S)
            DT=red(bv*mSv+mv*Av)
            Dr=strip(strip(DT,one),y)
            Hr=strip(strip(red(bv*Sz*Ev-ez*(z+2-v)*DT-mv*Sz*Pv),one),y)
            Mr=strip(mv,z)
            K=red(bv*Sz*(v-z)-ez*(Dr-bv*(z+2-x)))
            Eclean=red(eta*(v-z)*(Sz*e0-ez*(z+2-x)*strict(S))-ez*V-m*K)
            Edirty=strip(red(mv*(bv*Sz*e0-ez*(z+2-x)*(bv*strict(S)+V*AS)-V*Sz*P1)
                         +at(B,z)*S*(v-x)*Mr*K-V*S*Hr),x)
            assert (Eclean.degree(v),Edirty.degree(v))==(2,4)
            Tdirty=red((x-1)*(x-y)*(x-v))
            return D,[(H,ih),(k,ik),([0,1],iu)],Eclean,Edirty,V,Tdirty
        finally:
            q,inv=qa,ia

    D,guards,Eclean,Edirty,U,T=forms()
    place(1000033,(264181,457184,500017,542850,735853))
    G=GF(p)
    R,v,x,u=ring("v,x,u",G)
    V,v0,u0=ring("v,u",G)
    L,z0=ring("u",G)
    du=L.from_dict({(i,):a for i,a in enumerate(D)})
    d=R.from_dict({(0,0,i):a for i,a in enumerate(D)})
    def lift(F):
        A={}
        for e,a in F.items():
            assert a.denominator%p
            A[e]=q(a.numerator*inv(a.denominator))
        return R.from_dict(A)
    for a,ia in guards:
        a=R.from_dict({(0,0,i):c for i,c in enumerate(a)})
        assert (a*lift(ia)).rem(d)==1
    C,E,U,T=map(lift,(Eclean,Edirty,U,T))
    def at(F,a):
        return sum((c*v**i*a**j*u**k for (i,j,k),c in F.items()),R.zero).rem(d)
    def strict(F):
        return R.from_dict({(i,j+1,k):a*inv(j+1) for (i,j,k),a in F.items()})-F
    def drop(F):return V.from_dict(dict(F.rem(d).evaluate(x,0)))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        leaders,first,wide,entrance,rank4,head,dense=[],[],[],[],[],[],[]
        for w in gs:
            for dirty in (True,False):
                if dirty and w==1:
                    continue
                J=drop(at(E if dirty else C,w))
                n=4 if dirty else 2
                assert J.degree(v0)==n
                ld=L.from_dict({(j,):a for (i,j),a in J.items() if i==n})
                leaders.append(int(du.resultant(ld)))
                def unit(F):
                    return int(du.resultant(L.from_dict(dict(J.resultant(drop(F))))))
                ans=_ap_one_clean_exterior_probe_bank(x,1+2*u,U,T,w,gs,dirty,strict,at,unit)
                if dirty:
                    a,b=ans
                    first+=a
                    wide+=b
                else:
                    a,b,c,h=ans
                    entrance+=a
                    rank4+=b
                    head+=c
                    dense+=h
        receipt.append(tuple(prod_nonzero(values,n) for values,n in zip(
            (leaders,first,wide,entrance,rank4,head,dense),(9,20,80,5,20,25,60))))
    assert len(receipt)==4
    print("Width15 three early distinct outsiders, AP clean third and dirty exterior fourth")
    print("Exact D3 quotient: clean/dirty fifth paid v-degrees 2/4")
    print("p1000033: 36 leaders; dirty 80/320 first/wide; clean 20/80/100/240 entrance/wide/head/dense")
    print("Exact products by noncentral diagonal:",receipt)


def ap_three_early_exterior_fourth_double_clean():
    from itertools import permutations
    from sympy import GF
    from sympy.polys.rings import ring
    global q,inv
    qa,ia=q,inv
    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        _,_,D,W,_,U,_,m,*_=ap_early_u_frame(True)
        assert not divrem(u_eval(U,[1,2]),D)[1] and not divrem(u_eval(m,[1,2]),D)[1]
        assert len(m)==4 and m[-1]==scale(W,inv(6))
    finally:
        q,inv=qa,ia

    place(1000033,(264181,457184,500017,542850,735853))
    G=GF(p)
    R,v,x,u=ring("v,x,u",G)
    L,l,s=ring("v,u",G)
    S,s0=ring("u",G)
    def C(A):
        assert all(c.denominator%p for c in A)
        return R.from_dict({(0,0,i):q(c.numerator*inv(c.denominator)) for i,c in enumerate(A) if c})
    z=1+2*u
    D0=C(D)
    SD=S.from_dict({(i,):a for (j,k,i),a in D0.items()})
    def red(F):return F.rem(D0)
    def at(F,a):
        return red(sum((c*v**i*a**j*u**k for (i,j,k),c in F.items()),R.zero))
    def strict(F):
        return R.from_dict({(i,j+1,k):a*inv(j+1) for (i,j,k),a in F.items()})-F
    M=sum((C(a)*v**i for i,a in enumerate(m)),R.zero)
    M=red((M-M.compose([(v,z)])).exquo(v-z))
    assert M.degree(v)==2
    def lower(F):return L.from_dict(dict(red(F).evaluate(x,0)))
    ML=lower(M)
    lc=S.from_dict({(j,):a for (i,j),a in ML.items() if i==2})
    Li,_,h=lc.gcdex(SD)
    assert h==1
    Mc=red(M*R.from_dict({(0,0,i):a for (i,),a in Li.items()}))
    assert Mc.degree(v)==2 and all(a==1 and k==0 for (i,j,k),a in Mc.items() if i==2)
    def reduce(F):
        F=red(F)
        while F and F.degree(v)>1:
            j=F.degree(v)
            a=R.from_dict({(0,k,i):c for (d,k,i),c in F.items() if d==j})
            F=red(F-a*v**(j-2)*Mc)
        return F
    def norm(F):
        return int(SD.resultant(S.from_dict(dict(ML.resultant(lower(F))))))
    def inverse(F):
        A=[u**i*v**j for j in range(2) for i in range(3)]
        C=[reduce(a*F) for a in A]
        B=[[int(f.get((j,0,i),0)) for j in range(2) for i in range(3)] for f in C]
        ans=solve(trans(B),[1]+[0]*5)
        Y=sum((c*a for c,a in zip(ans,A)),R.zero)
        assert reduce(F*Y)==1
        return Y
    def sm(A):
        return sum(A,R.zero)
    def dot(A,B):return sm(a*b for a,b in zip(A,B))
    def cross(A,B):return A[0]*B[1]-A[1]*B[0]
    def ratio(n,d):return reduce(n*inverse(d))
    def perp(A):return [A[1],-A[0]]
    def det0(A):
        n=len(A)
        ans=R.zero
        for j in permutations(range(n)):
            t=R.one
            for i in range(n):
                t=reduce(t*A[i][j[i]])
            ans+=(-1)**sum(j[i]>j[k] for i in range(n) for k in range(i+1,n))*t
        return reduce(ans)
    def system(B):
        ir=inverse(det0(B))
        def fit(A):
            return [reduce(ir*det0([r[:j]+[a]+r[j+1:] for r,a in zip(B,A)])) for j in range(4)]
        return fit
    def interp(A,B):
        ans=R.zero
        for j,a in enumerate(A):
            Q=R.one
            d=R.one
            for i,b in enumerate(A):
                if i!=j:
                    Q*=x-b
                    d=reduce(d*(a-b))
            ans+=Q*reduce(B[j]*inverse(d))
        return red(ans)

    Dp=(x-z)*(x-v)
    P3=[Dp,Dp*x,Dp*x*x]
    R3=list(map(strict,P3))
    def P2(a):return [at(f,a) for f in P3[:2]]
    def R2(a):return [at(f,a) for f in R3[:2]]
    Z,V=R2(z),R2(v)
    Izv=inverse(cross(Z,V))
    Sz=(x-1)*(x-1-u)
    N43=reduce(at(strict(Sz),v)*inverse(at(Sz,z)))
    def coeff(F):
        H=strict(F)
        a,b=at(H,z),at(H,v)-N43*at(F,z)
        return [reduce(Izv*cross([a,b],[Z[1],V[1]])),
                reduce(Izv*cross([Z[0],V[0]],[a,b]))]
    def Nread(F,r,a):
        return reduce(at(strict(F),a)+dot(r,coeff(F)))

    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        P_G=sm(c*ga**i*x**i for i,c in enumerate(P))
        Gz,Gv=at(P_G,z),at(P_G,v)
        wread,pulse,head,side,line=[],[],[],[],[]
        early,repeatw,repeats,fresh=[],[],[],[]
        repeat_pair,old_dirty,new_dirty=[],[],[]
        for w in gs:
            Rw=R2(w)
            k=perp(Rw)
            Lz,Lv=dot(Z,k),dot(V,k)
            pulse.append(norm(Lz*Gv-Lv*Gz))
            F0=strict(Dp*(x-w))
            Hw=at(F0,w)
            wread.append(norm(Hw))
            z0,v0=-Lz,-Lv
            rW=[-a for a in Rw]
            old=interp((z,v),(z0,v0))
            middle=interp((z,v,w),(z0,v0,R.zero))
            jw=-Hw
            nW=ratio(Nread(old,rW,w),jw)
            left=perp([(z-w)*Gv*a-(v-w)*Gz*b for a,b in zip(Z,V)])
            ell=[-w,1]
            pw=P2(w)
            il=inverse(dot(pw,left))
            for s1 in gs:
                if s1==w:
                    continue
                Hs=at(F0,s1)
                head.append(norm(Hs))
                side.append(norm((z-s1)*Lz*Gv-(v-s1)*Lv*Gz))

                A=reduce(dot(R2(s1),left)*il)
                rr=[reduce(A*a-b) for a,b in zip(pw,R2(s1))]
                rZ,rV=[[-a for a in b] for b in (Z,V)]
                assert not reduce(dot(rr,left))
                def row(c,Pg,r):return [Pg,dot(r,left),dot(r,ell),c*dot(r,ell)]
                args=(z,v,w,s1)
                fit=system([row(z,Gz,rZ),row(v,Gv,rV),row(w,R.zero,rW),row(s1,R.zero,rr)])
                f=strict(Dp*x*(x-w))
                early.append(norm(fit([-at(f,a) for a in args])[1]))
                kz,kv,kw=[reduce(dot(r,left)) for r in (rZ,rV,rW)]
                po=interp((z,v),(kz,kv))
                pm=interp((z,v,w),(kz,kv,kw))
                pn=interp(args,(kz,kv,kw,R.zero))
                J=fit([R.zero,N43*kz,Nread(po,rW,w),Nread(pm,rr,s1)])
                pc=coeff(pn)
                h0=strict(Dp*(x-w)*(x-s1))
                E=fit([-at(h0,a) for a in args])
                W1=[pc[i]-J[1]*left[i]-(J[2]+w*J[3])*ell[i] for i in range(2)]
                W2=[E[1]*left[i]+(E[2]+w*E[3])*ell[i] for i in range(2)]
                repeatw.append(norm(cross(W1,W2)))
                repeats.append(norm(at(h0,s1)))
                k1=perp(left)
                js=-Hs
                rs=[reduce(ratio(js,jw)*a) for a in rW]
                nS=ratio(Nread(middle,rs,s1),js)
                new=interp(args,(z0,v0,R.zero,R.zero))
                n0=ratio(dot(coeff(new),rW),jw)
                eW=ratio(-at(h0,w),jw)
                eS=ratio(-at(h0,s1),js)
                repeat_pair.extend((norm(at(h0,w)),norm(at(h0,s1))))
                fit_low=system([[Gz,z0,dot(rZ,ell),z*dot(rZ,ell)],
                                [Gv,v0,dot(rV,ell),v*dot(rV,ell)],
                                [R.zero,R.zero,jw,w*jw],
                                [R.zero,R.zero,js,s1*js]])
                Al=fit_low([-at(h0,a) for a in args])
                Jl=fit_low([R.zero,N43*z0,Nread(old,rW,w),Nread(middle,rs,s1)])
                old_dirty.append(norm(Al[1]))
                CL=coeff(new)
                rows1=[CL[i]-Jl[1]*k[i]-(Jl[2]+Jl[3])*ell[i] for i in range(2)]
                rows2=[Al[1]*k[i]+(Al[2]+Al[3])*ell[i] for i in range(2)]
                new_dirty.append(norm(cross(rows1,rows2)))
                for t in gs:
                    if t in (w,s1):
                        continue
                    affine=lambda a,b:reduce(((s1-t)*a+(t-w)*b)*inv(s1-w))
                    line.append(norm(at(strict(new),t)*affine(eW,eS)
                                     -at(h0,t)*(n0-affine(nW,nS))))
                    A0=dot(k1,pc)-(J[2]+t*J[3])*dot(k1,ell)
                    B0=(E[2]+t*E[3])*dot(k1,ell)
                    fresh.append(norm(at(strict(pn),t)*B0-at(h0,t)*A0))
        receipts.append(tuple(prod_nonzero(A,n) for A,n in zip(
            (wread,pulse,head,side,line,repeat_pair,old_dirty,new_dirty,early,repeatw,repeats,fresh),
            (5,5,20,20,60,40,20,20,20,20,20,60))))
    assert len(receipts)==4
    print("Width15 three early distinct outsiders, AP double-clean exterior third/fourth")
    print("Exact D3 by deflated mu U quadratic, with actual clean F4 / defect primitive")
    print("p1000033: 20+20 endpoint, 80+80 line, 240 rank-one defect; late-dirty 160/80/80; high-local 80/80/80/240")
    print("Exact products by noncentral diagonal:",receipts)


def ap_three_early_dirty_repeated_gaussian_fifth():
    from sympy import QQ
    from sympy.polys.rings import ring
    global q,inv
    qa,ia=q,inv
    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        data=ap_early_u_frame(True)
        _,k,*_=data
        A,v,s=ring("v,s",QQ)
        R,u,t=ring("u,s",QQ)
        q=lambda a:A(a)
        def inv(a):
            f=A(a)
            assert f.degree(v)==f.degree(s)==0
            return A(QQ.one/f.LC)
        def box(F,j):
            return R.from_dict({(i,l):c for i,a in enumerate(F)
                                for (k,l),c in A(a).items() if k==j})
        F0,D0=ap_three_early_repeat5_forms(data,v,0,lambda F:u_eval(u_mu(F),[s]))
        assert all(A(a).degree(v)<=3 for a in F0) and all(A(a).degree(v)<=1 for a in D0)
        K=box(k,0)
        d=box(D0,1).exquo(K)
        n=-box(D0,0).exquo(K)
        Q2=4*u*u+u-2
        assert not (n-d).rem(Q2)
        assert d.degree(u)==n.degree(u)==6
        old=sum((box(F0,i)*n**i*d**(3-i) for i in range(4)),R.zero)
        assert old.degree(u)==26
        old=old.exquo(u**3*K*(u-1)**2*(u-2)**2*Q2)
        assert old.degree(u)==15
    finally:
        q,inv=qa,ia

    place(1000033,(264181,457184,500017,542850,735853))
    H,k,D,W,e,U,T,m,B,*_=ap_early_u_frame()
    def scalar(F,s,deg):
        out=[0]*(deg+1)
        for (i,),a in F.evaluate(t,s).items():
            assert a.denominator%p
            out[i]=q(a.numerator*inv(a.denominator))
        assert out[-1]
        return out
    def hom(F,n,d):
        ans=[]
        D=[1]
        for a in F[::-1]:
            ans=add(mul(ans,n),mul(D,a))
            D=mul(D,d)
        return ans
    def evsimple(F,a):return u_eval(F,[a])
    y,z=[1,1],[1,2]
    Uy,Uz=u_eval(U,y),u_eval(U,z)
    guard=mul(mul(Uy,Uz),sub(z,y))
    unit0,unit1,smpl,local,hull=[],[],[],[],[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        for s in gs:
            N,D,S=scalar(n,s,6),scalar(d,s,6),scalar(old,s,15)
            unit0.append(norm(N,D))
            unit1.append(norm(D,S))
            bv=hom(B,N,D)
            p0=u_sub(u_scale(T,mul(e,sub(D,N))),
                     u_scale(u_mul([[-1],[1]],U),bv))
            pa=u_mu(p0)
            assert not evsimple(pa,s)
            paa=u_mu(pa)
            pb=u_mu(u_mul([[q(-s)],[1]],p0))
            Z=u_mul([scale(N,-1),D],T)
            muZ=u_mu(Z)
            As,Bs=evsimple(paa,s),evsimple(pb,s)
            for t0 in gs:
                if t0==s:
                    continue
                At,Bt=evsimple(paa,t0),evsimple(pb,t0)
                smpl.append(norm(sub(mul(As,Bt),mul(Bs,At)),S))
                if s==1:
                    continue
                det0=sub(mul(evsimple(p0,s),
                             sub(mul(Bs,evsimple(muZ,t0)),mul(evsimple(muZ,s),Bt))),
                         mul(mul(evsimple(Z,s),Bs),evsimple(pa,t0)))
                local.append(norm(det0,S))
            if s==1:
                continue
            for a in gs:
                if a==1:
                    continue
                Q,rem=divrem([q(c*ga**i) for i,c in enumerate(P)],mul([-1,1],[q(-a),1]))
                assert len(Q)==4 and not rem
                A0=mul(mul(sub(mul(D,z),N),Uz),compose(Q,y))
                A1=mul(mul(sub(N,mul(D,y)),Uy),compose(Q,z))
                EQ=sub(mul(mul(scale(mul(k,H),3),hom(m,N,D)),add(A0,A1)),
                       mul(mul(bv,hom([[a] for a in Q],N,D)),guard))
                hull.append(norm(EQ,S))
    print("Width15 three early distinct outsiders, AP dirty repeated Gaussian fifth")
    print("Exact old graph degree 6, retained 26 to 15; p1000033 20/20 pivots, 80/64/64 simple/same-label/new-label:")
    print(tuple(prod_nonzero(x,n) for x,n in zip((unit0,unit1,smpl,local,hull),(20,20,80,64,64))))


def ap_three_early_dirty_fresh_gaussian_fifth_singular():
    global q,inv
    qa,ia=q,inv
    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        _,_,_,_,_,U,_,m,_,_,_,_,_,e2,f2=ap_early_u_frame(True)
        assert len(e2)<=3 and len(f2)<=3
        Q=u_eval(u_mu(m),[1])
        assert scale(Q,-24)==mul([1,1],[10,-27,15])
        assert ev(u_eval(u_mu(U),[1]),-1)==ev(u_eval(u_mu([[]]+U),[1]),-1)
        assert ev(u_eval(u_mu(U),[1]),-1)
    finally:
        q,inv=qa,ia
    place(1000033,(264181,457184,500017,542850,735853))
    H,k,D,W,e,U,T,m,B,Ce,Cf,Ze,Zf,e2,f2=ap_early_u_frame()
    E0=u_scale(u_mu(T),[-1])
    Sf=u_trim(u_sub([[]]+U,u_scale(T,U[2])))
    F0=u_mu(Sf)
    unit,alias,regular,notzero=[],[],[],[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        for s0 in gs:
            phi=lambda F:u_eval(u_mu(F),[s0])
            Q=phi(m)
            assert len(Q)==4 and Q[-1]
            s,a,d,b,ii,ev0,red,*_=q3_drop_ring(Q)
            v=b(red(phi([[]]+U)),ii(red(phi(U))))
            ih,ik,id3=[ii(red(c)) for c in (H,k,D)]
            U0=[b(ih,red(c)) for c in U]
            B0=[b(s(inv(3)),ih,ik,red(c)) for c in B]
            hit=lambda F,x:ev0([red(c) for c in F],x)
            Bv=ev0(B0,v)
            c=b(ih,hit(m,v),ii(Bv))
            eta=b(s(inv(3)),red(e),ik,ih,ih)
            al=b(Bv,ii(eta))
            be=a(v,b(U0[2],al))
            cd=b(c,d(c,ev0(U0,v)))
            unit0=b(s(inv(3)),ik,id3)
            unit1=b(unit0,ih)
            h0=lambda F,x:b(unit0,hit(F,x))
            h1=lambda F,x:b(unit1,hit(F,x))
            def pm(A,B):
                C=[[]]*(len(A)+len(B)-1)
                for i,f in enumerate(A):
                    for j,g in enumerate(B):
                        C[i+j]=a(C[i+j],b(f,g))
                return C
            M=[red(c) for c in m]
            Be=pm([red(c) for c in B],[red(c) for c in e2])
            Bf=pm([red(c) for c in B],[red(c) for c in f2])
            def Qold(P,w):
                # [P(v) M(w)-P(w) M(v)]/(v-w), padded to degree two.
                p0,m0=ev0(P,w),ev0(M,w)
                F=[d(b(x,m0),b(y,p0)) for x,y in zip((P+[[]]*4)[:4],(M+[[]]*4)[:4])]
                h=F[3]
                g=a(F[2],b(w,h))
                f=a(F[1],b(w,g))
                assert not a(F[0],b(w,f))
                return f,g,h
            def crosses(E,F):
                A=d(b(E[2],F[0]),b(F[2],E[0]))
                B0=d(b(E[2],F[1]),b(F[2],E[1]))
                C=d(b(E[1],F[0]),b(F[1],E[0]))
                return B0,d(b(A,A),b(B0,C))
            E4=a(hit(E0,v),b(c,h0(Ce,v)))
            F4=a(b(ih,hit(F0,v)),b(c,h1(Cf,v)))
            for w0 in gs:
                if w0==1:
                    continue
                w=s(w0)
                Uw,Tw,Bw=ev0(U0,w),hit(T,w),ev0(B0,w)
                notzero.append(norm(crosses(Qold(Be,w),Qold(Bf,w))[1],Q))
                E=[b(cd,Tw,d(h1(Ze,w),Bv)),
                   d(b(cd,a(h0(Ce,w),b(al,Bw))),b(Uw,E4)),b(s(-1),E4)]
                F=[b(cd,Tw,d(b(ih,h1(Zf,w)),b(be,eta))),
                   d(b(cd,a(h1(Cf,w),b(be,Bw))),b(Uw,F4)),b(s(-1),F4)]
                J,cross=crosses(E,F)
                if w0==s0:
                    # In characteristic zero this common old root is a_5=0,
                    # and the actual repeated clean label has dirty physical fifth.
                    assert not ev0(E,b(s(-1),Uw)) and not ev0(F,b(s(-1),Uw))
                    alias.append(norm(J,Q))
                else:
                    (unit if s0==1 else regular).append(norm(cross,[10,-27,15] if s0==1 else Q))
    print("Width15 three early distinct outsiders, AP dirty fresh fifth: singular C0")
    print("p1000033: 16 unit-clean-clock, 16 repeated clean-clock, 48 distinct quadratic cuts; 80 nonzero-R old quotients:",
          tuple(prod_nonzero(z,n) for z,n in zip((unit,alias,regular,notzero),(16,16,48,80))))


def ap_three_early_dirty_fourth_clean_gaussian_fifth():
    global q,inv
    qa,ia=q,inv
    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        _,_,_,_,_,U,_,m,*_=ap_early_u_frame(True)
        Q0=u_eval(u_mu(m),[1])
        assert scale(Q0,-24)==mul([1,1],[10,-27,15])
        assert ev(u_eval(u_mu(U),[1]),-1)==ev(u_eval(u_mu([[]]+U),[1]),-1)
        assert ev(u_eval(u_mu(U),[1]),-1)
    finally:
        q,inv=qa,ia

    from itertools import combinations
    place(1000033,(264181,457184,500017,542850,735853))
    H,k,_,_,e,U0,T0,m,B0,*_=ap_early_u_frame()
    first,leads,invis,sixth,dpiv,same,diff=[],[],[],[],[],[],[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        for w in gs:
            old=u_eval(u_mu(m),[w])
            assert len(old)==4 and old[-1]
            if w==1:
                old=[10,-27,15]
            s,a,d,b,ii,ev0,red,lag,itp,_=q3_drop_ring(old)
            n=len(old)-1
            v=b(red(u_eval(u_mu([[]]+U0),[w])),ii(red(u_eval(m,[w]))))
            ih,ik=ii(red(H)),ii(red(k))
            U=[b(ih,red(c)) for c in U0]
            T=[red(c) for c in T0]
            B=[b(s(inv(3)),ih,ik,red(c)) for c in B0]
            g=b(ih,ev0([red(c) for c in m],v),ii(ev0(B,v)))
            de=d(g,ev0(U,v))
            ide=ii(de)
            eta=b(s(inv(3)),red(e),ik,ih,ih)
            al=b(ev0(B,v),ii(eta))
            # Genuine first-four nulls: T-alpha*(g-U) and (v-X)*(g-U).
            P=[list(map(red,p)) for p in (u_add(T,u_scale(U,al)),u_sub([[]]+U,u_scale(U,v)))]
            M=list(map(u_mu,P))
            M2=list(map(u_mu,M))
            XW=[u_mu(u_sub([[]]+p,u_scale(p,[w]))) for p in P]
            ws=s(w)
            pW=[ev0(p,ws) for p in P]
            W=[ev0(f,ws) for f in M2+XW]
            iw=ii(pW[1])
            assert all(not ev0(f,ws) for f in M)
            H0=list(map(red,u_sub(u_scale(P[0],pW[1]),u_scale(P[1],pW[0]))))
            NH0=u_mu(H0)
            first.extend(norm(ev0(NH0,s(t)),old) for t in gs if t!=w)
            # Fit each genuine grade-four strict error in g*E2, from the four dirty reads.
            X=[s(1),a(s(1),[0,1]),a(s(1),b(s(2),[0,1]))]
            invG=[ii(ev0(U,x)) for x in X]
            L=lag(X)
            fit=[itp(L,[b(s(-1),ev0(f,x),gi) for x,gi in zip(X,invG)]) for f in M]
            ig=ii(g)
            C=[b(d(b(s(-1),ev0(f,v),ig),ev0(p,v)),ide) for f,p in zip(M,fit)]
            def rec(x):
                G0=[b(s(-1),al),d(v,x)]
                Pf=[[ev0(p,x),z,[]] for p,z in zip(P,G0)]
                Ux=ev0(U,x)
                R=[[ev0(f,x),d(ev0(p,x),b(h,Ux)),h] for f,p,h in zip(M,fit,C)]
                return Pf,R
            def psub(P,Q,c,e):return [d(b(c,x),b(e,y)) for x,y in zip(P,Q)]
            for x0 in gs:
                x=s(x0)
                Fa,R=rec(x)
                Q=psub(R[0],R[1],pW[1],pW[0])
                if x0==w:
                    assert not Q[0]
                    Q=Q[1:]
                if x0==1:
                    # The remaining formal g=1/2 root matches old row one,
                    # even if the separate g=0 factor has just been removed.
                    assert not ev0(Q,s(half))
                    q0=Q[-1]
                    Q=[a(Q[1],b(s(half),q0)),q0] if len(Q)==3 else [q0]
                leads.append(norm(Q[-1],old))
                if len(Q)==1:
                    continue
                k0=len(Q)-1
                ip=ii(Q[-1])
                J=[b(ip,c) for c in Q]
                assert J[-1]==[1]
                rr,plus,times,sc,nm=ap_monic_nested_algebra(old,J)
                def cs(x):return rr([x])
                def ci(x):return cs(s(x))
                def diff0(x,y):return plus(x,sc(y,-1))
                def lift(A):return list(map(cs,A))
                def cross(A,B):return diff0(times(A[0],B[1]),times(A[1],B[0]))
                def plusv(A,B):return [plus(x,y) for x,y in zip(A,B)]
                def scalev(A,c):return [times(a,c) for a in A]
                def det3(A,B,C):
                    return plus(diff0(times(A[0],cross(B[1:],C[1:])),
                                      times(A[1],cross([B[0],B[2]],[C[0],C[2]]))),
                                      times(A[2],cross(B[:2],C[:2])))
                def inv0(x):
                    basis=[[[0]*i+[1] if j==k else [] for j in range(k0)]
                           for k in range(k0) for i in range(n)]
                    def flat(F):
                        D=rr(F)+[[]]*k0
                        return [c for d in D[:k0] for c in (d+[0]*n)[:n]]
                    B0=trans([flat(times(x,y)) for y in basis])
                    out=solve(B0,[1]+[0]*(n*k0-1))
                    y=[out[i*n:(i+1)*n] for i in range(k0)]
                    assert rr(times(x,y))==[[1]]
                    return y
                fa=list(map(rr,Fa))
                ra=list(map(rr,R))
                pw=lift(pW)
                W0=lift(W)
                Z=cross(fa,pw)
                invis.append(nm(Z))
                iz=inv0(Z)
                tw=times(ra[1],cs(iw))
                for t in gs:
                    if t==w:
                        continue
                    tx=s(t)
                    Ls=times(cross(lift([ev0(f,tx) for f in M]),pw),iz)
                    row=scalev(pw,times(Ls,tw))+scalev(fa,times(Ls,ci(x0-w)))
                    err=plusv(row,scalev(lift([ev0(f,tx) for f in M2+XW]),ci(-1)))
                    sixth.append(next((z for z in
                        (nm(cross([err[i],err[j]],[W0[i],W0[j]]))
                         for i,j in combinations(range(4),2)) if z),0))
                for y0 in gs:
                    yc=s(y0)
                    Fy,Ry=rec(yc)
                    double=x0==y0==1
                    if double:
                        D0=lift(C)+[[],[]]
                    else:
                        gy=lift([Fy[0][1],Fy[1][1]])
                        den=cross(gy,fa)
                        dpiv.append(nm(den))
                        if y0 in (1,x0):
                            continue  # the unique matching defect duplicates row one or six
                        fy0=lift([Fy[0][0],Fy[1][0]])
                        g7=times(sc(cross(fy0,fa),-1),inv0(den))
                        fy=plusv(fy0,scalev(gy,g7))
                        gamma=times(cross(fy,pw),iz)
                        base=[plus(plus(cs(A),times(cs(B),g7)),times(cs(C0),times(g7,g7)))
                              for A,B,C0 in Ry]
                        D0=plusv(base,scalev(ra,sc(gamma,-1)))+scalev(fa,times(gamma,ci(y0-x0)))
                    for t in gs:
                        tx=s(t)
                        if t==w:
                            vals=(nm(cross([D0[i],D0[j]],[W0[i],W0[j]]))
                                  for i,j in combinations(range(4),2))
                            same.append(next((z for z in vals if z),0))
                        else:
                            Ls=times(cross(lift([ev0(f,tx) for f in M]),pw),iz)
                            row=scalev(ra,Ls)+scalev(fa,times(Ls,ci(x0-w)))
                            err=plusv(row,scalev(lift([ev0(f,tx) for f in M2+XW]),ci(-1)))
                            vals=(nm(det3([D0[i] for i in r],[W0[i] for i in r],[err[i] for i in r]))
                                  for r in combinations(range(4),3))
                            diff.append(next((z for z in vals if z),0))
    R=(first,leads,invis,sixth,dpiv,same,diff)
    counts=tuple(map(len,R))
    assert counts==(80,100,96,384,464,320,1280)
    print("Width15 three early distinct outsiders, AP dirty first four and clean Gaussian fifth")
    print("p1000033: first/receiver leaders/detectors/sixth/seventh pivots/eighth repeat/fresh",counts)
    print(tuple(prod_nonzero(x,n) for x,n in zip(R,counts)))


def five_dirty_pairs_quadratic_clean_bank():
    from functools import reduce
    from itertools import permutations

    place(10079,(613,2326,5040,7754,9467))
    W={v:q(sum(P[k]*v**j*inv(k-j) for k in range(1,6) for j in range(k)))
       for v in nodes}
    assert all(W[v] and W[v]==W[q(1-v)] for v in nodes)
    psum=lambda A:reduce(add,A,[])
    comb=lambda A,a:psum(scale(x,y) for x,y in zip(A,a))
    reflect=lambda U:[psum(U),sub(scale(U[1],-1),scale(U[2],2)),U[2]]

    def marked(U,diagonal,t,roots):
        Q=[1]
        for a in roots:
            Q=mul(Q,[q(-a),1])
        coeffs=[sub([q(sum(v*t**(i+j+1)*inv(i+j+1) for i,v in enumerate(Q)))],
                    scale(diagonal,q(ev(Q,t)*t**j))) for j in range(3)]
        return scale(mul(comb(U,[1,t,t*t]),psum(mul(x,y) for x,y in zip(U,coeffs))),W[t])

    def second(U,h,a,b):
        return sub(marked(U,h,b,(a,)),marked(U,h,a,(a,)))

    def third(U,h,a,b,c):
        return comb([marked(U,h,t,(a,b)) for t in (a,b,c)],(c-b,a-c,b-a))

    def cuts(U,h,a,b,d,e):
        return second(U,h,a,b),second(reflect(U),h,q(1-e),q(1-d))

    counter=[0]*4
    rank_leads,cuts5,cuts3,binary_leads=[],[],[],[]
    for a,b,c,d,e in permutations(nodes):
        A=[add([q(a**(j+1)*inv(j+1))],[0,q(-a**j)]) for j in range(3)]
        E=[add([q((1-e**(j+1))*inv(j+1))],[0,q(-e**j)]) for j in range(3)]
        U=[sub(mul(A[(j+1)%3],E[(j+2)%3]),mul(A[(j+2)%3],E[(j+1)%3]))
           for j in range(3)]
        symmetric=q(a+e-1)==0
        if symmetric:
            assert a!=e and q(2*a-1)
            z=q(a*(a-1)*inv(2*a-1))
            l=[q(ev(V,z)) for V in A]
            assert l==[q(ev(V,z)) for V in E] and l[0]==q(a*a*inv(2*a-1)) and l[0]
            # Homogeneous basis l0*X-l1, l0*X^2-l2; variable is alpha/beta.
            B=[[q(-l[2]),q(-l[1])],[0,l[0]],[l[0]]]
            f,g=cuts(B,[z],a,b,d,e)
            assert len(f)==len(g)==3 and len(gcd_poly(f,g))==1
            binary_leads.extend((l[0],f[-1],g[-1]))
            counter[3]+=1
            V=[divrem(R,[q(-z),1]) for R in U]
            assert all(not rem for _,rem in V)
            U=[R for R,_ in V]
        lead=max(U,key=len)
        assert len(lead)==3-symmetric and len(reduce(gcd_poly,U))==1
        rank_leads.append(lead[-1])
        f,g=cuts(U,[0,1],a,b,d,e)
        t=third(U,[0,1],a,b,c)
        assert len(f)==len(g)==len(t)==6-2*symmetric
        (cuts3 if symmetric else cuts5).extend((f[-1],g[-1],t[-1]))
        fg=gcd_poly(f,g)
        mirror=symmetric and q(b+d-1)==0
        assert len(fg)==(4 if mirror else 1) and len(gcd_poly(fg,t))==1
        counter[2 if mirror else int(symmetric)]+=1
    assert counter==[96,16,8,24]
    print("Width15 five weighted dirty pairs: quadratic defect, five actual clean Gaussian reads")
    print("p10079: 96 degree5 / 16 degree3 / 8 mirror third cuts / 24 binary rank-one:",
          tuple(prod_nonzero(A,n) for A,n in
                ((rank_leads,120),(cuts5,288),(cuts3,72),(binary_leads,72))))


def ap_three_early_fixed_fourth_regular():
    _ap_three_early_fixed_fourth_exact()
    place(10079,(613,2326,5040,7754,9467))
    data=ap_early_u_frame()
    _,_,_,_,_,U,_,m,*_=data
    interp=trans([solve([[q(w**j) for j in range(4)] for w in range(4)],
                       [int(i==j) for j in range(4)]) for i in range(4)])
    def interpolate(values):
        C=[]
        for row in interp:
            z=[]
            for c,v in zip(row,values):
                z=add(z,scale(v,c))
            C.append(z)
        return C
    y,z=[1,1],[1,2]
    Uy,Uz=u_eval(U,y),u_eval(U,z)
    products=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        singular,old_cuts,simple,hull=[],[],[],[]
        for v in gs:
            if v==1:
                continue
            for s in gs:
                phi,pn,ell,old,guard=_ap_three_early_fixed_fourth_model(data,v,s)
                Cstar=phi(m)
                frames=[ap_early_univariate(data,v,w,phi) for w in range(4)]
                E,F=[u_quotient(interpolate([r[i] for r in frames]),[[q(-v)],[1]])
                     for i in (0,1)]
                R=old[0][1]
                assert len(Cstar)==len(R)==4
                singular.append(norm(Cstar,R))
                res=_ap_w_padded_resultant(E,F)
                assert len(res)==79 and len(guard)==29
                S,rem=divrem(res,guard)
                assert not rem and len(S)==51
                for (a,P),n in zip(old,(3,6,9,6)):
                    assert len(P)==n+1
                    def affine(P0):
                        l=add(P0[1],mul(a,P0[2]))
                        assert not divrem(add(P0[0],mul(a,l)),P)[1]
                        return divrem(l,P)[1],divrem(P0[2],P)[1]
                    e0,e1=affine(E)
                    f0,f1=affine(F)
                    old_cuts.append(norm(sub(mul(e1,f0),mul(f1,e0)),P))
                    S,rem=divrem(S,P)
                    assert not rem
                assert len(S)==27
                M2=u_mu(u_mu(pn))
                U1=u_mu(u_mul([[q(-s)],[1]],pn))
                for t in gs:
                    if t!=s:
                        cut=sub(mul(u_eval(M2,[s]),u_eval(U1,[t])),
                                mul(u_eval(U1,[s]),u_eval(M2,[t])))
                        simple.append(norm(cut,S))
                for a in gs:
                    if a in (1,v):
                        continue
                    Rg=[1]
                    for b in gs:
                        if b not in (1,v,a):
                            Rg=mul(Rg,[q(-b),1])
                    Rg=[[c] for c in Rg]
                    Y=mul(mul(Uz,u_eval(Rg,y)),u_eval(ell,y))
                    Z=mul(mul(Uy,u_eval(Rg,z)),u_eval(ell,z))
                    A=[sub(mul(z,Y),mul(y,Z)),sub(Z,Y)]
                    Hpoly=u_add(u_scale(u_mul(Rg,u_mul(ell,ell)),mul([0,1],mul(Uy,Uz))),
                                u_mul(pn,A))
                    Hpoly=u_quotient(u_quotient(Hpoly,[scale(y,-1),[1]]),[scale(z,-1),[1]])
                    assert len(Hpoly)<=3
                    Hpoly+=[[]]*(3-len(Hpoly))
                    test=gcd_poly(gcd_poly(S,_ap_w_padded_resultant(E,Hpoly)),
                                  _ap_w_padded_resultant(F,Hpoly))
                    assert len(test)==1
                    hull.append(test[0])
        products.append(tuple(prod_nonzero(A,n) for A,n in
            ((singular,20),(old_cuts,80),(simple,80),(hull,60))))
    assert len(products)==4
    print("Width15 three early distinct outsiders, regular AP, dirty fresh Gaussian fourth")
    print("20 exact characteristic-zero roles: resultant 78/50/26")
    print("p10079: singular/old/simple/six-clock hull 80/320/320/240:",products)


def ap_both_early_regular_fresh():
    ap_early_exact_degree_identities()
    place(1000033,(264181,457184,500017,542850,735853))
    udata=ap_early_u_frame()
    receipts=[]
    for ga in nodes:
        gs=[q(a*inv(ga)) for a in nodes]
        Er,Dr=[],[]
        for v in gs:
            if v==1:
                continue
            for w in gs:
                if w in (1,v):
                    continue
                for s in gs:
                    for m in (1,2):
                        def phi(a):
                            for _ in range(m):
                                a=u_mu(a)
                            return u_eval(a,[s])
                        E,F,D,R=ap_early_univariate(udata,v,w,phi)
                        assert tuple(map(len,(E,F,D,R)))==(23,20,9,4),(ga,v,w,s,m,tuple(map(len,(E,F,D,R))))
                        Eg,Dg=gcd_poly(E,F),gcd_poly(D,R)
                        assert len(Eg)==len(Dg)==1,(ga,v,w,s,m,Eg,Dg)
                        Er.append(Eg[0])
                        Dr.append(Dg[0])
        receipts.append((prod_nonzero(Er,120),prod_nonzero(Dr,120)))
    assert len(receipts)==5
    print("Width15 both-early fresh Gaussian AP, first five dirty: 280 exact degree identities")
    print("600/600 full-degree paid coprimalities at p1000033:",receipts)


def sqrt2_exact_coefficients():
    assert pow(2,(p-1)//2,p)==p-1
    zero,one=(0,0),(1,0)
    scalar=lambda x:(q(x),0)
    def plus(a,b):
        return q(a[0]+b[0]),q(a[1]+b[1])
    def minus(a,b):
        return q(a[0]-b[0]),q(a[1]-b[1])
    def times(*terms):
        x,y=one
        for a,b in terms:
            x,y=q(x*a+2*y*b),q(x*b+y*a)
        return x,y
    def nm(a):
        return q(a[0]**2-2*a[1]**2)
    def recip(a):
        d=inv(nm(a))
        return q(a[0]*d),q(-a[1]*d)
    def evaluate(A,t):
        v=zero
        for a in reversed(A):
            v=plus(times(v,t),a)
        return v
    def strict(A):
        J=[zero]+[times(a,scalar(inv(j+1))) for j,a in enumerate(A)]
        return [minus(a,b) for a,b in zip(J,A+[zero])]
    def affine(x,u,y,v):
        L=times(minus(v,u),recip(minus(y,x)))
        return [minus(u,times(x,L)),L]
    def shift(A,b):
        return [plus(a,times(d,scalar(-b))) for a,d in zip([zero]+A,A+[zero])]
    return scalar,plus,minus,times,nm,recip,evaluate,strict,affine,shift

def clean_f5_h_quadratic(K,y,z,hy,hz,Q,G,v,w,hv,hw,left):
    # Read h R_2 + c P_G on the two outsiders and two clean Gaussian reads.
    s,a,d,m,n,iv,evk,nk,lnk,shift=K
    extern=lnk(y,m(left[0],iv(hy)),z,m(left[1],iv(hz)))
    card=lnk(y,m(evk(G,y),iv(hy)),z,m(evk(G,z),iv(hz)))
    fv,fw=d(m(left[2],iv(hv)),evk(extern,v)),d(m(left[3],iv(hw)),evk(extern,w))
    Qv,Qw=evk(Q,v),evk(Q,w)
    Bv,Bw=evk(card,v),evk(card,w)
    det=d(m(Qw,Bv),m(Qv,Bw))
    di=iv(det)
    b=m(d(m(fw,Bv),m(fv,Bw)),di)
    c=m(d(m(Qv,fw),m(Qw,fv)),di)
    L,R=extern+[s(0)],card+[s(0)]
    fit=[d(a(g,m(b,q0)),m(c,r)) for g,q0,r in zip(L,Q,R)]
    for x,h,f in zip((y,z,v,w),(hy,hz,hv,hw),left):
        assert a(m(h,evk(fit,x)),m(c,evk(G,x)))==f
    return fit,n(det)


def double_single_dead_nonbinary_star_nonzero_kh():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,evk,nk,lnk,shift=K
    y,z=(2,1),(2,q(-1))
    hy,hz=(half,half),(half,q(-half))
    one=s(1)
    Q=[s(2),s(-4),one]
    T=shift(Q,1)
    mT=nk(T)
    slope=lambda x:d(m(s(2),x),s(10*inv(3)))
    h1=s(-5*inv(16))
    receipt=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        G=[s(c*ga**i) for i,c in enumerate(P)]
        assert n(evk(G,y)) and n(evk(G,z))
        scale_units,rank,repeat,fresh=[],[],[],[]
        for t in gs:
            if t==1:
                continue
            tt=s(t)
            mt=evk(mT,tt)
            ht=m(s(-1),mt,iv(slope(tt)))
            scale_units.append(n(m(mt,slope(tt),evk(T,tt))))
            mS=nk(shift(T,t))
            AM,e=clean_f5_h_quadratic(K,y,z,hy,hz,Q,G,one,tt,h1,ht,
                                      [s(0)]*3+[m(s(-1),evk(T,tt))])
            BN,f=clean_f5_h_quadratic(K,y,z,hy,hz,Q,G,one,tt,h1,ht,
                                      [m(s(-1),evk(mS,x)) for x in (y,z,one,tt)])
            assert e==f
            rank.append(e)
            repeat.extend(n(evk(BN,x)) for x in (y,z,one,tt))
            for w in gs:
                if w in (1,t):
                    continue
                ww=s(w)
                beta=s(w-t-2)
                U=d(m(beta,evk(mT,ww)),evk(T,ww))
                V=d(evk(AM,ww),m(beta,slope(ww)))
                fresh.append(n(a(m(U,evk(BN,ww)),m(evk(mS,ww),V))))
        receipt.append(tuple(prod_nonzero(xs,nr) for xs,nr in
                             ((scale_units,4),(rank,4),(repeat,16),(fresh,12))))
    assert len(receipt)==5
    print("Width15 dead nonbinary STAR double/single with nonzero pooled Kh: p211")
    print("20/20 scale and fit units, 80 repeats, 60 fresh seventh cuts:",receipt)


def zero_kappa_ap_models(K):
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    y,z=(2,1),(3,2)
    hy,hz=(half,half),(q(3*inv(4)),inv(4))
    Q=[m(y,z),d(s(0),a(y,z)),s(1)]
    U2=m(invk(evk(Q,s(1))),s(half))
    U=[m(U2,v) for v in Q]
    bh=d(s(1),m(s(2*inv(3)),U2))
    mm,mm2=nk(U),nk(nk(U))
    B=lnk(y,m(evk(mm2,y),invk(hy)),z,m(evk(mm2,z),invk(hz)))
    assert n(bh)
    return y,z,hy,hz,Q,U,bh,mm,mm2,B,shift(Q,1)

def zero_kappa_ap_nonbinary():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    y,z,hy,hz,Q,U,bh,mm,mm2,B,T=zero_kappa_ap_models(K)
    cross,first,second,clean=[],[],[],[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        G=[s(c*ga**j) for j,c in enumerate(P)]
        Py,Pz=evk(G,y),evk(G,z)
        assert n(Py) and n(Pz)
        for i,v in enumerate(gs):
            t=s(v)
            clean.append(n(d(m(s(v-3),bh,evk(mm2,t)),
                           m(evk(B,t),d(m(s(v-3),evk(mm,t)),evk(U,t))))))
            for w in gs[:i]:
                cross.append(n(d(m(Py,hz,d(z,t),d(z,s(w))),
                                 m(Pz,hy,d(y,t),d(y,s(w))))))
            if v==1:
                continue
            first.append(n(evk(nk(T),t)))
            for w in gs:
                if w not in (1,v):
                    second.append(n(evk(nk(shift(T,v)),s(w))))
    print("Width15 two early distinct outsiders, zero-kappa AP nonbinary: p211")
    print("50/20/60 clean-rank and 25 actual clean-fifth tests:",
          tuple(prod_nonzero(v,c) for v,c in zip((cross,first,second,clean),(50,20,60,25))))


def ap0_binary_fourth_coeff(K,U,bh1,mm,mm2,B,v):
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    vv=s(v)
    return m(d(m(evk(B,vv),evk(mm,vv),bh1),evk(mm2,vv)),invk(evk(U,vv)))

def ap0_binary_fifth_denominator(K,B,bh1,Cv,v,ww):
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    return d(m(evk(B,ww),bh1),m(Cv,d(ww,s(v+2))))

def double_single_zero_kappa_repeat_fifth():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    y,z,hy,hz,Q,U,bh,mm,mm2,B,_=zero_kappa_ap_models(K)
    bh1=invk(bh)
    assert all(evk(U,w)==s(0) for w in (y,z))
    result=[]
    for ga in nodes:
        units=[]
        for v in (q(x*inv(ga)) for x in nodes):
            Cv=ap0_binary_fourth_coeff(K,U,bh1,mm,mm2,B,v)
            for ww in (y,z):
                # Outside fifth equals one of the old clocks. Do not evaluate C(w).
                units.append(n(ap0_binary_fifth_denominator(K,B,bh1,Cv,v,ww)))
        result.append(prod_nonzero(units,10))
    assert len(result)==5
    print("Width15 double/single zero-kappa binary AP repeated fifth: p211")
    print("50 literal same-outside denominators by diagonal:",result)


def ap0_binary_gaussian_fifth(K,U,bh1,mm,B,Ct,v,w):
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    ww=s(w)
    k=ap0_binary_fifth_denominator(K,B,bh1,Ct[v],v,ww)
    Nf=m(evk(U,ww),d(Ct[v],Ct[w]),invk(k))
    h5=m(a(Nf,evk(mm,ww)),bh1)
    j5=d(d(s(0),evk(U,ww)),m(s(w-v-2),Nf))
    return k,h5,j5


def double_single_dead_binary_zero_kh(ap=True):
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    if ap:
        y,z,hy,hz,Q,U,bh,mm,mm2,B,_=zero_kappa_ap_models(K)
        bh1=invk(bh)
    else:
        y,z=(2,1),(2,q(-1))
        Q=[s(2),s(-4),s(1)]
        U=[m(s(-half),c) for c in Q]
        mm,bh1=nk(U),s(3*inv(4))
    result=[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        if ap:
            Ct={v:ap0_binary_fourth_coeff(K,U,bh1,mm,mm2,B,v) for v in gs}
        cuts=[]
        for v in gs:
            vv=s(v)
            h4=m(evk(mm,vv),bh1)
            j4=m(s(-1 if ap else -half),evk(U,vv))
            Jv=m(j4,invk(h4))
            for w in gs:
                if w==v:
                    continue
                ww=s(w)
                if ap:
                    _,h5,j5=ap0_binary_gaussian_fifth(K,U,bh1,mm,B,Ct,v,w)
                else:
                    assert q(3*v-2*w-1)
                    h5,j5=m(evk(mm,ww),bh1),m(s(-half),evk(U,ww))
                Jw=m(j5,invk(h5))
                for alpha in (y,z):
                    cuts.append(n(d(m(d(vv,alpha),Jv,evk(Q,ww)),
                                    m(d(ww,alpha),Jw,evk(Q,vv)))))
        result.append(prod_nonzero(cuts,40))
    assert len(result)==5
    mode="AP" if ap else "STAR"
    print(f"Width15 dead binary {mode} double/single with zero pooled Kh at alpha: p211")
    print("200 two-Gaussian/old-outsider contrast norms by diagonal:",result)


def double_single_dead_binary_nonzero_kh_two_dirty():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    receipt=[]
    for ap in (True,False):
        if ap:
            y,z,hy,hz,Q,U,bh,mm,mm2,B,_=zero_kappa_ap_models(K)
            bh1=invk(bh)
        else:
            y,z=(2,1),(2,q(-1))
            hy,hz=(half,half),(half,q(-half))
            U=[s(-1),s(2),s(-half)]
            mm=nk(U)
        branch=[]
        for ga in nodes:
            gs=[q(x*inv(ga)) for x in nodes]
            G=[s(c*ga**j) for j,c in enumerate(P)]
            Py,Pz=evk(G,y),evk(G,z)
            assert n(Py) and n(Pz)
            if ap:
                Ct={v:ap0_binary_fourth_coeff(K,U,bh1,mm,mm2,B,v) for v in gs}
            cuts=[]
            for v in gs:
                vv=s(v)
                if ap:
                    h4,j4=m(evk(mm,vv),bh1),d(s(0),evk(U,vv))
                else:
                    h4,j4=m(s(3*inv(4)),evk(mm,vv)),m(s(-half),evk(U,vv))
                Jv=m(j4,invk(h4))
                for w in gs:
                    if w==v:
                        continue
                    ww=s(w)
                    if ap:
                        _,h5,j5=ap0_binary_gaussian_fifth(K,U,bh1,mm,B,Ct,v,w)
                    else:
                        assert q(3*v-2*w-1)
                        h5,j5=m(s(3*inv(4)),evk(mm,ww)),m(s(-half),evk(U,ww))
                    A=lnk(vv,Jv,ww,m(j5,invk(h5)))
                    cuts.append(n(d(m(Py,evk(A,z),hz,d(z,s(1))),
                                    m(Pz,evk(A,y),hy,d(y,s(1))))))
            branch.append(prod_nonzero(cuts,20))
        assert len(branch)==5
        receipt.append(branch)
    print("Width15 dead binary AP/STAR with two dirty and nonzero pooled Kh: p211")
    print("100 AP and 100 STAR terminal exterior contrasts by diagonal:",receipt)


def binary_high_kh_linear(K,A,V):
    s,a,d,m,n,iv,*_=K
    R=[row[:]+[c] for row,c in zip(A,V)]
    assert len(R)==len(V) and all(len(row)==len(V)+1 for row in R)
    for i in range(len(R)):
        j=next(j for j in range(i,len(R)) if n(R[j][i]))
        z=iv(R[j][i])
        R[j],R[i]=R[i],[m(c,z) for c in R[j]]
        for j in range(len(R)):
            if j!=i and R[j][i]!=s(0):
                z=R[j][i]
                R[j]=[d(c,m(z,b)) for c,b in zip(R[j],R[i])]
    return [row[-1] for row in R]


def binary_high_kh_fit(K,X,V):
    s,a,d,m,n,iv,*_=K
    rows=[]
    for x in X:
        row=[s(1)]
        for _ in X[1:]:
            row.append(m(row[-1],x))
        rows.append(row)
    return binary_high_kh_linear(K,rows,V)


def binary_high_kh_distinct_one_dirty(ap):
    place(1579,(403,772,790,808,1177))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,evk,nk,lnk,shift=K
    Z,O=s(0),s(1)
    if ap:
        y,z,hy,hz,Q,U,bh,mm,mm2,B,_=zero_kappa_ap_models(K)
        bi=iv(bh)
    else:
        y,z=(2,1),(2,q(-1))
        hy,hz=(half,half),(half,q(-half))
        U=[s(-1),s(2),s(-half)]
        mm,bi=nk(U),s(3*inv(4))
    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        xs=[s(q(x*inv(ga))) for x in nodes]
        G=[s(c*ga**j) for j,c in enumerate(P)]
        bank=[[] for _ in range(7)]
        if ap:
            Ct={v[0]:ap0_binary_fourth_coeff(K,U,bi,mm,mm2,B,v[0]) for v in xs}
        for v in xs:
            hv=m(evk(mm,v),bi)
            jv=m(s(-1 if ap else -half),evk(U,v))
            for w in xs:
                if w==v:
                    continue
                if ap:
                    _,hw,jw=ap0_binary_gaussian_fifth(K,U,bi,mm,B,Ct,v[0],w[0])
                else:
                    assert q(3*v[0]-2*w[0]-1)
                    hw,jw=m(evk(mm,w),bi),m(s(-half),evk(U,w))
                Jv,Jw=m(jv,iv(hv)),m(jw,iv(hw))
                R=binary_high_kh_fit(K,(y,z,v,w),(hy,hz,hv,hw))
                MR=nk(R)
                C=lnk(y,m(evk(MR,y),iv(hy)),z,m(evk(MR,z),iv(hz)))
                dj=m(d(evk(MR,v),m(evk(C,v),hv)),iv(jv))
                for rho in [None]+xs:
                    if rho is None:
                        A=lnk(v,Jv,w,Jw)
                        other=None
                    else:
                        AA=lnk(y,m(evk(G,y),iv(m(hy,d(rho,y)))),
                               z,m(evk(G,z),iv(m(hz,d(rho,z)))))
                        if rho not in (v,w):
                            bank[0].append(n(d(m(Jv,evk(AA,w)),m(Jw,evk(AA,v)))))
                            continue
                        other,Jother=(w,Jw) if rho==v else (v,Jv)
                        hr,jr=(hv,jv) if rho==v else (hw,jw)
                        A=[m(Jother,iv(evk(AA,other)),c) for c in AA]
                        Jr=d(jr,m(evk(A,rho),hr))
                        bank[0].append(n(m(Jother,Jr)))
                    B0=[a(f,m(dj,g)) for f,g in zip(C,A)]
                    bank[1].extend(n(evk(B0,x)) for x in ((y,z,v,w) if rho is None else (y,z,other)))
                    for t in xs:
                        if t in ((v,w) if rho is None else (other,)):
                            continue
                        S=nk(shift(R,t[0]))
                        for raw in ((False,True) if t==rho else (False,)):
                            if raw:
                                # The second dead rho column uses its actual normalized difference.
                                D=m(s(-1),evk(B0,t),iv(dj))
                                hh,ff=O,O
                            else:
                                hh=m(evk(MR,t),iv(evk(B0,t)))
                                ff=d(hh,evk(R,t))
                                bank[2].append(n(m(hh,ff,evk(B0,t))))
                            if rho is None:
                                points=(v,w,t)
                                Hs=(hv,hw,hh)
                                MP=binary_high_kh_fit(K,points,[Z,Z,m(s(-1),ff,iv(hh))])
                                NP=binary_high_kh_fit(K,points,[m(evk(S,x),iv(h)) for x,h in zip(points,Hs)])
                            else:
                                def row(x,h,j):
                                    return [h,m(x,h),m(x,x,h),evk(G,x),j]
                                mat=[row(y,hy,m(s(-1),evk(A,y),hy)),
                                     row(z,hz,m(s(-1),evk(A,z),hz)),
                                     row(v,hv,Jr if rho==v else Z),row(w,hw,Jr if rho==w else Z)]
                                mat+=[[O,t,m(t,t),Z,D] if raw else row(t,hh,Z)]
                                mf=binary_high_kh_linear(K,mat,[Z]*4+[m(s(-1),ff)])
                                ns=binary_high_kh_linear(K,mat,[evk(S,x) for x in (y,z,v,w)]+[Z if raw else evk(S,t)])
                                MP,NP=mf[:3],ns[:3]
                            repeats=(y,z,v,w,t) if rho is None else ((y,z,other) if raw else (y,z,other,t))
                            bank[3].extend(n(evk(NP,x)) for x in repeats)
                            if raw:
                                bank[4].append(n(evk(S,t)))  # Sole active rho; h=J=0.
                            elif rho is not None and t!=rho:
                                # Row seven rho: the old physical profile is a known solution.
                                MR2=nk(MR)
                                ts=binary_high_kh_linear(K,mat,[evk(MR2,x) for x in (y,z,v,w,t)])
                                beta=d(d(rho,t),s(2))
                                rows=[(a(O,d(evk(MP,rho),m(beta,evk(B0,rho)))),d(mf[4],m(beta,dj))),
                                      (evk(NP,rho),ns[4]),(evk(ts[:3],rho),ts[4])]
                                pivots=[n(d(m(A0,B1),m(A1,B0x))) for i,(A0,A1) in enumerate(rows)
                                        for B0x,B1 in rows[i+1:]]
                                bank[5].append(next((f for f in pivots if f),0))
                            for x in xs:
                                if x in (v,w,t):
                                    continue
                                beta=d(d(x,t),s(2))
                                V=a(O,d(evk(MP,x),m(beta,evk(B0,x))))
                                F=d(evk(R,x),m(beta,evk(MR,x)))
                                bank[6].append(n(d(m(F,evk(NP,x)),m(evk(S,x),V))))
        receipts.append(tuple(prod_nonzero(y,nm) for y,nm in zip(bank,(100,200,220,1060,40,120,600))))
    assert len(receipts)==4
    return receipts


def binary_high_kh_repeated_star_one_dirty():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,iv,evk,nk,lnk,shift=K
    O,Z=s(1),s(0)
    y,z=(2,1),(2,q(-1))
    hy,hz=(half,half),(half,q(-half))
    Q=[s(2),s(-4),O]
    T=shift(Q,1)
    mT=nk(T)
    mu2=nk(mT)
    P0=[s(-inv(6)),s(1),s(-5*inv(12))]
    mP0=nk(P0)
    B=lambda x:d(m(s(2),x),s(10*inv(3)))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        xs=[s(q(x*inv(ga))) for x in nodes]
        G=[s(c*ga**i) for i,c in enumerate(P)]
        A=lnk(y,m(evk(G,y),iv(m(hy,d(O,y)))),z,m(evk(G,z),iv(m(hz,d(O,z)))))
        A=[m(iv(evk(A,O)),c) for c in A]
        mate=[m(s(-1),B(x),iv(evk(A,x))) for x in (y,z)]
        bank=[[] for _ in range(6)]
        bank[0].extend(n(d(b,s(4*inv(3)))) for b in mate)
        for t in xs:
            if t==O:
                continue
            mt=evk(mT,t)
            S=nk(shift(T,t[0]))
            c0=m(s(-1),evk(mT,O))
            mat=[[O,x,m(x,x),m(evk(G,x),iv(h))] for x,h in ((y,hy),(z,hz))]
            mat+=[[O,O,O,Z],[O,t,m(t,t),Z]]
            def fit(left,a0,h_slope=Z):
                c=m(left[2],iv(c0)) if h_slope==Z else s(4*inv(5))
                vals=[a(m(g,iv(h)),m(c,a0,evk(A,x))) for g,h,x in zip(left,(hy,hz),(y,z))]
                vals+=[a(h_slope,m(c,d(a0,s(4*inv(3))))),
                       m(s(-1),left[3],iv(mt),a(B(t),m(a0,evk(A,t))))]
                return binary_high_kh_linear(K,mat,vals)[:3]
            X=(y,z,O,t)
            Mval=[Z]*3+[m(s(-1),evk(T,t))]
            Nval=[m(s(-1),evk(S,x)) for x in X]
            Tval=[m(s(-1),evk(mu2,x)) for x in X]
            pairs=[[fit(V,k) for k in (Z,O)] for V in (Mval,Nval,Tval)]
            def affine(pair,x):
                u,v=[evk(R,x) for R in pair]
                return [u,d(v,u)]
            bank[1].extend(n(evk(S,x)) for x in (O,t))
            for xi in (y,z):
                b,c=affine(pairs[1],xi),affine(pairs[2],xi)
                bank[2].append(n(d(m(b[0],c[1]),m(b[1],c[0]))))
            for x in xs:
                if x in (O,t):
                    continue
                b0,b1=affine(pairs[1],x)
                M0,M1=affine(pairs[0],x)
                beta=d(d(x,t),s(2))
                V0,V1=d(M0,m(beta,B(x))),d(M1,m(beta,evk(A,x)))
                C=d(m(beta,evk(mT,x)),evk(T,x))
                N0=evk(S,x)
                D0,D1=a(m(C,b0),m(N0,V0)),a(m(C,b1),m(N0,V1))
                bank[3].extend(n(a(D0,m(D1,j))) for j in mate)
                a0=m(s(-1),D0,iv(D1))
                hn=a(b0,m(b1,a0))
                ht=m(s(-1),mt,iv(a(B(t),m(a0,evk(A,t)))))
                hx=m(s(-1),N0,iv(hn))
                jt,jx=m(a0,evk(A,t),ht),m(a0,evk(A,x),hx)
                bank[4].append(n(m(D1,hn,evk(T,t))))
                def base_Nj(x,h,j):
                    return a(a(evk(mP0,x),m(s(4*inv(3)),j)),m(s(-10*inv(9)),h))
                theta=m(d(d(jt,m(s(4*inv(3)),ht)),evk(P0,t)),iv(evk(T,t)))
                coeff=fit([Z]*3+[base_Nj(t,ht,jt)],a0,s(2*inv(3)))
                actual=a(base_Nj(x,hx,jx),m(theta,a(evk(mT,x),m(a(B(x),m(a0,evk(A,x))),hx))))
                bank[5].append(n(d(actual,m(evk(coeff,x),hx))))
        receipt.append(tuple(prod_nonzero(z,nm) for z,nm in zip(bank,(2,8,8,24,12,12))))
    assert len(receipt)==4
    return receipt


def double_single_dead_binary_nonzero_kh_one_dirty():
    print("Width15 dead binary one dirty, nonzero pooled Kh: distinct AP/STAR p1579")
    print("AP:",binary_high_kh_distinct_one_dirty(True))
    print("STAR:",binary_high_kh_distinct_one_dirty(False))
    print("Repeated STAR mate/scale/slopes/cross/lift/Nj at p211:",binary_high_kh_repeated_star_one_dirty())


def zero_kappa_ap_binary():
    place(211,(55,82,106,130,157))
    K=sqrt2_exact_coefficients()
    s,a,d,m,n,invk,evk,nk,lnk,shift=K
    y,z,hy,hz,Q,U,bh,mm,mm2,B,_=zero_kappa_ap_models(K)
    bh1=invk(bh)
    H=lnk(y,hy,z,hz)
    rows,clean,six,quartic,third=[],[],[],[],[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        G=[s(c*ga**i) for i,c in enumerate(P)]
        B_G=lnk(y,m(evk(G,y),invk(hy)),z,m(evk(G,z),invk(hz)))
        Ct={v:ap0_binary_fourth_coeff(K,U,bh1,mm,mm2,B,v) for v in gs}
        for i,v in enumerate(gs):
            vv=s(v)
            h4,j4=m(evk(mm,vv),bh1),d(s(0),evk(U,vv))
            assert n(h4)
            Qv,bv=evk(Q,vv),evk(B_G,vv)
            assert n(Qv)
            Jv=m(j4,invk(h4))
            for j,w in enumerate(gs):
                ww=s(w)
                k,h5,j5=ap0_binary_gaussian_fifth(K,U,bh1,mm,B,Ct,v,w)
                rows.append(n(k))
                clean.append(n(h5))
                assert n(h5)
                if w==v:
                    continue
                Qw,bw=evk(Q,ww),evk(B_G,ww)
                Jw=m(j5,invk(h5))
                ell=lnk(vv,m(d(h4,evk(H,vv)),invk(Qv)),
                        ww,m(d(h5,evk(H,ww)),invk(Qw)))
                R=[s(0)]*4
                for u,x in enumerate(Q):
                    for k,y0 in enumerate(ell):
                        R[u+k]=a(R[u+k],m(x,y0))
                for k,y0 in enumerate(H):
                    R[k]=a(R[k],y0)
                mR,mp=nk(R),nk(shift(shift(Q,v),w))
                for t in gs:
                    tt=s(t)
                    six.append(n(evk(mR,tt)))
                    if t in (v,w):
                        continue
                    if j<i:
                        quartic.append(n(evk(mp,tt)))
                    Qt,bt=evk(Q,tt),evk(B_G,tt)
                    A=d(m(Qt,bw),m(bt,Qw))
                    C=d(m(Qv,bt),m(bv,Qt))
                    third.append(n(a(m(Jv,s(v-t),A),m(Jw,s(w-t),C))))
    print("Width15 two early distinct outsiders, zero-kappa AP binary: p211")
    print("125/125 fifth, 500 sixth, 150 quartic and 300 three-visible:",
          tuple(prod_nonzero(v,c) for v,c in
                zip((rows,clean,six,quartic,third),(125,125,500,150,300))))


def q3_drop_ring(P):
    assert len(P)>=2 and P[-1]
    n=len(P)-1
    def val(A):return divrem(A,P)[1]
    def s(x):return [q(x)] if q(x) else []
    def a(*L):
        out=[]
        for x in L:out=add(out,x)
        return out
    def d(x,y):return sub(x,y)
    def m(*L):
        z=s(1)
        for x in L:z=val(mul(z,x))
        return z
    def ii(x):
        out=solve(trans([(val([0]*j+x)+[0]*n)[:n] for j in range(n)]),[1]+[0]*(n-1))
        assert m(x,out)==[1]
        return out
    def evalx(C,x):
        y=[]
        for c in reversed(C):y=a(m(y,x),c)
        return y
    def val_u(c):return val(c)
    def lag(X):
        basis=[]
        for i,x in enumerate(X):
            b=[s(1)]
            f=s(1)
            for j,y in enumerate(X):
                if j==i:continue
                b=[a(c,m(s(-1),y,z)) for c,z in zip([[]]+b,b+[[]])]
                f=m(f,d(x,y))
            fact=ii(f)
            basis.append([m(c,fact) for c in b])
        return basis
    def interp(V,Y):
        return [a(*(m(r[i],b) for r,b in zip(V,Y))) for i in range(3)]
    def dotq(x,y):return a(*(m(a0,b0) for a0,b0 in zip(x,y)))
    return s,a,d,m,ii,evalx,val_u,lag,interp,dotq

def drop_q3_one_frame(dat,ga,v,kind,repeat_outside=False,*,outer_client=None,old_override=None):
    H,k,D,W,e,Un,Tn,mn,Bn,*_=dat
    if kind==3:Q=D
    else:Q=u_eval(mn,[v])
    if old_override is not None:
        Q=old_override
    s,a,d,m,ii,evx,vl,lag,itp,dot=q3_drop_ring(Q)
    u=[0,1]
    H0,kk=vl(H),vl(k)
    kin=ii(kk)
    ih=ii(H0)
    U=[m(vl(x),ih) for x in Un]
    def h(x):return a(s(1),m(d(x,s(1)),kin))
    def d1(x):return m(s(2*inv(3)),a(x,h(x)))
    X=[s(1),a(s(1),u),a(s(1),m(s(2),u))]
    G=[evx(U,x) for x in X]
    if kind==3 and v==1:
        assert not G[2]
        b=norm(u_eval(Bn,[1]),Q)
        assert b
        return b,[]
    assert (not G[2])==(kind==3)
    t=m(s(2),u,d(m(s(3),u),s(2)),ih)
    N=[ [[],[],[]], [u,[],[]], [d(m(s(2),u),t),t,[]] ]
    Vlag=lag(X)
    v=s(v)
    if kind==3:
        g4=m(vl(u_eval(mn,v)),m(s(3),kk),ii(vl(u_eval(Bn,v))))
        assert norm(g4,Q)
        drop=2
        dirty=[0,1,3]
    else:
        g4=[]
        drop=3
        dirty=[0,1,2]
    vv=v
    X=X+[vv];G=G+[g4]
    DD=d(g4,evx(U,vv))
    inv_delta=ii(DD)
    def targets(w,g):
        return [d(w,s(1)),a(d(m(s(half),w,w),w),g),
                a(d(m(s(inv(3)),w,w,w),m(w,w)),m(d1(w),g))]
    t4=targets(vv,g4)
    r4=[dot(row,t4) for row in Vlag]
    Nd=[row+[[]] for row in N]+[r4+[[]]]
    P=itp(lag([X[i] for i in dirty]),[G[i] for i in dirty])
    GL=lag([X[i] for i in dirty])
    def cols(N,X,G):
        L=[[a(c,s(1)) if i==j else c for j,c in enumerate(r)] for i,r in enumerate(N)]
        xx=[m(x,x,x) for x in X]
        xg=[m(x,g) for x,g in zip(X,G)]
        f=[d(g,evx(P,x)) for x,g in zip(X,G)]
        Lf=[dot(r,f) for r in L]
        xf=[m(x,b) for x,b in zip(X,f)]
        E=[d(dot(r,xx),m(s(inv(4)),x,xxi)) for r,x,xxi in zip(L,X,xx)]
        F=[dot(r,xg) for r in L]
        J=[d(m(x,lf),a(dot(r,xf),dot(r,Lf))) for x,lf,r in zip(X,Lf,L)]
        return E,F,J
    E,F,J=cols(Nd,X,G)
    j0=ii(J[drop])
    def read(E):
        j=m(E[drop],j0)
        poly=itp(GL,[m(d(E[i],m(j,J[i])),ii(G[i])) for i in dirty])
        return j,poly
    jE,pE=read(E);jF,pF=read(F)
    def fifth(wc,z):
        t5=targets(wc,z)
        lh=m(d(m(d(h(wc),s(1)),z),dot(U,t5)),inv_delta)
        tprev=[d(b,m(lh,pow0)) for b,pow0 in zip(t5,[s(1),vv,m(vv,vv)])]
        r5=[dot(row,tprev) for row in Vlag]+[lh]
        E,F,J=cols([r+[[]] for r in Nd]+[r5+[[]]],X+[wc],G+[z])
        q0=d(E[-1],a(m(J[-1],jE),m(z,evx(pE,wc))))
        q1=d(F[-1],a(m(J[-1],jF),m(z,evx(pF,wc))))
        return q0,q1,J[-1]
    if outer_client is not None:
        return outer_client(Q,X,P,J[drop],fifth)
    vint=vv[0]
    if repeat_outside:
        # Old y is dirty; old z is clean here only in the clean-third branch.
        # Matching that old defect would be a literal padded duplicate.
        candidates=[(vl([1,1]),False),(vl([1,2]),kind==3)]
    else:
        gs=[q(z*inv(ga)) for z in nodes]
        candidates=[(s(w),isdirty) for w in gs for isdirty in (False,True)
                    if not ((isdirty and (w==1 or (kind==3 and w==vint)))
                            or (not isdirty and kind==4 and w==vint))]
    cuts=[]
    for wc,isdirty in candidates:
        z=evx(P,wc) if isdirty else []
        q0,q1,_=fifth(wc,z)
        h1=gcd_poly(gcd_poly(Q,q0),q1)
        assert len(h1)==1,(kind,ga,vint,wc,isdirty,h1)
        cuts.append(h1[0])
    return None,cuts



def ap_three_early_clean_third_gauss_fourth():
    place(10079,(613,2326,5040,7754,9467))
    data=ap_early_u_frame()
    it=trans([solve([[w**j for j in range(5)] for w in range(5)],
                   [int(i==j) for j in range(5)]) for i in range(5)])
    def client(ga,Q,X,U,Jz,fifth):
        s,a,d,m,ii,evx,vl,*_=q3_drop_ring(Q)
        basis=[[0]*i+[1] for i in range(3)]
        arith=(a,m,lambda f,b:m(f,s(b)),lambda f:norm(f,Q),basis,lambda a:(a+[0]*3)[:3])
        ap,ps,neg,pm,pe,strict,_,_=ap_distinct_outer_polynomials(arith)
        z=X[2]
        assert Jz==evx(U,z)
        p=pm([z,s(-1)],U)
        gs=[q(b*inv(ga)) for b in nodes]
        first=prod_nonzero([norm(pe(strict(p),s(t)),Q) for t in gs],5)
        shift=prod_nonzero([norm(pe(strict(pm([s(-t),s(1)],p)),s(r)),Q)
                            for t in gs for r in gs if r!=t],20)
        # The clean exterior fifth: retain the true e-defect residual divided by w-z.
        E,Jw=_ap_drop_fifth_polynomials(Q,fifth,[],it)
        lead,red,plus,times,sc,norm2=ap_cubic_pair_algebra(Q,z,E)
        one=[[1]]
        arith=(plus,times,sc,norm2,[one],lambda _:[])
        v,w=[z],[[],[1]]
        Pg=[sc(one,c*ga**i) for i,c in enumerate(P)]
        U0=[red([b]) for b in U]
        T0=[one]
        pm2=ap_distinct_outer_polynomials(arith)[3]
        for t in (X[0],X[1],X[3]):
            T0=pm2(T0,[red([scale(t,-1)]),one])
        pair=_ap_three_early_weighted_clean_pair(arith,gs,Pg,U0,T0,v,w,[Jz],red(Jw))
        return (first,shift,lead)+pair
    result=[]
    for ga in nodes:
        if ga==half:
            continue
        row=[drop_q3_one_frame(data,ga,q(v*inv(ga)),3,outer_client=lambda *xs:client(ga,*xs))
             for v in nodes if v!=ga]
        result.append(tuple(prod_nonzero(list(vals),4) for vals in zip(*row)))
    assert len(result)==4
    print("Width15 three early distinct outsiders, AP clean third and fresh Gaussian fourth: p10079")
    print("Dirty fifth 80/320; clean fifth leads/support 16/16, first/twice/head/basis 80 each, cross 320")
    print("Exact products by noncentral diagonal:",result)


def _ap_drop_fifth_polynomials(Q,fifth,g5,interp):
    s,a,_,m,_,evx,*_=q3_drop_ring(Q)
    values=[fifth(s(w),evx(g5,s(w))) for w in range(5)]
    def read(k):
        return [a(*(m(s(c),P[k]) for c,P in zip(row,values))) for row in interp]
    return read(0),read(2)


def _ap_clean_fourth_dirty_fifth_tests(Q,X,U,Jv,raw,ga,gs):
    s,a,d,m,ii,evx,vl,lag,*_=q3_drop_ring(Q)
    n=len(Q)-1
    basis=[[0]*i+[1] for i in range(n)]
    arith=(a,m,lambda f,b:m(f,s(b)),lambda x:norm(x,Q),basis,lambda a:(a+[0]*n)[:n])
    ap,ps,neg,pm,pe,strict,strip,_=ap_distinct_outer_polynomials(arith)
    P1=strip(raw,X[:3])
    assert len(P1)==2
    lead=norm(P1[1],Q)
    w=m(s(-1),P1[0],ii(P1[1]))
    v=X[3]
    Uv=pe(U,v)
    assert Uv==Jv
    X0=X[:3]+[w]
    d4=[s(1)]
    for x in X0:
        d4=pm(d4,[m(s(-1),x),s(1)])
    Dmu=strict(d4)
    Pg=[s(c*ga**i) for i,c in enumerate(P)]
    fit=[]
    for x,pol in zip(X0,lag(X0)):
        fit=ap(fit,ps(pol,m(pe(Pg,x),ii(pe(U,x)))))
    support=prod_nonzero([norm(pe(fit,s(t)),Q) for t in gs if t!=1],4)
    p0=pm([v,s(-1)],U)
    mp=strict(p0)
    mv=strict(U)
    lam=m(s(-1),pe(mp,v),ii(Jv))
    Dv=pe(d4,v)
    d0=m(s(-1),pe(Dmu,v),ii(Jv))
    cuts=[]
    for t in gs:
        st=s(t)
        if st==v:
            continue
        Ut=pe(U,st)
        Jt=m(Jv,pe(mp,st),ii(pe(mp,v)))
        dt=m(d(m(Dv,pe(mv,st),ii(Uv)),pe(Dmu,st)),ii(Jt))
        B0=m(d(pe(d4,st),m(Dv,Ut,ii(Uv))),ii(m(d(v,st),Ut)))
        Hm=strict(pm([m(s(-1),st),s(1)],p0))
        h0=m(s(-1),pe(Hm,v),ii(Jv))
        ht=m(s(-1),pe(Hm,st),ii(Jt))
        for r in gs:
            sr=s(r)
            if sr==v or r==t:
                continue
            z=m(d(sr,v),ii(d(st,v)))
            lh=a(h0,m(z,d(ht,h0)))
            ld=a(d0,m(z,d(dt,d0)))
            c0=d(a(m(Dv,pe(mv,sr),ii(Uv)),m(B0,pe(mp,sr))),pe(Dmu,sr))
            c1=d(m(B0,lam),ld)
            cuts.append(norm(d(m(pe(Hm,sr),c1),m(lh,c0)),Q))
    return lead,support,prod_nonzero(cuts,12)


def _ap_clean_fourth_clean_fifth_tests(Q,X,U,Jv,raw,gs):
    from itertools import permutations
    lead,red,plus,times,sc,norm2=ap_cubic_pair_algebra(Q,X[3],raw)
    one=[[1]]
    v,w=[X[3]],[[],[1]]
    arith=(plus,times,sc,norm2,[one],lambda _:[])
    ap,ps,neg,pm,pe,strict,_,_=ap_distinct_outer_polynomials(arith)
    con=lambda a:sc(one,a)
    U0=[red([x]) for x in U]
    T0=[one]
    for z in X[:3]:
        T0=pm(T0,[red([scale(z,-1)]),one])
    Uv,Uw=pe(U0,v),pe(U0,w)
    assert [Jv]==Uv
    dv=plus(w,sc(v,-1))
    R=times(times(dv,Uv),Uw)
    Tv,Tw=pe(T0,v),pe(T0,w)
    Z0,Z1=times(Tw,Uv),times(Tv,Uw)
    L=[plus(times(v,Z0),sc(times(w,Z1),-1)),plus(Z1,sc(Z0,-1))]
    f=neg(ap(ps(T0,R),pm(L,U0)))
    assert not pe(f,v) and not pe(f,w)
    H=strict(f)
    Hv=pe(H,v)
    D=pm([sc(v,-1),one],[sc(w,-1),one])
    P=[D,[[]]+D,[[],[]]+D]
    Wcheck=strict(neg(pm(D,U0)))  # vanishes on even a fourth dirty clock
    R=list(map(strict,P))
    Rv=[pe(F,v) for F in R]
    def det3(A):
        out=[]
        for row in permutations(range(3)):
            odd=sum(row[i]>row[j] for i in range(3) for j in range(i+1,3))%2
            term=times(times(A[0][row[0]],A[1][row[1]]),A[2][row[2]])
            out=plus(out,sc(term,-1) if odd else term)
        return out
    first,sparse,dense=[],[],[]
    for t in gs:
        tx=con(t)
        if tx==v:
            continue
        Pt=[pe(F,tx) for F in P]
        Rt=[pe(F,tx) for F in R]
        Ht=pe(H,tx)
        first.extend((norm2(pe(Wcheck,tx)),norm2(Ht)))
        for r in gs:
            rx=con(r)
            if rx==v or r==t:
                continue
            Rr=[pe(F,rx) for F in R]
            sparse.append(norm2(det3([Pt,Rt,Rr])))
            row=[plus(sc(times(Ht,a),t-r),sc(times(Hv,b),r-X[3][0])) for a,b in zip(Rv,Rt)]
            dense.append(norm2(det3([Pt,row,Rr])))
    return (lead,norm2(Hv))+tuple(prod_nonzero(A,n) for A,n in
                                  ((first,8),(sparse,12),(dense,12)))


def _ap_fixed_fourth_clean_fifth_old():
    from sympy import Poly, QQ, Symbol, resultant
    global q,inv
    qa,ia=q,inv
    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        u,v,w=map(Symbol,("u","v","w"))
        _,_,_,_,_,U,_,m,*_=ap_early_u_frame(True)
        Q=u_mu(m)
        R=u_trim(u_sub(u_sub(u_mu([[]]+U),u_scale(m,[v])),u_scale(Q,[3])))
        assert len(Q)==5 and len(R)==4
        def expr(A):
            return sum(c*u**i*w**j for j,r in enumerate(A) for i,c in enumerate(r))
        S=Poly(resultant(expr(Q),expr(R),w),u,v,domain=QQ)
        assert S.degree(u)==21
        S=S.exquo(Poly(u**6*(u-1)**2*(u-2),u,v,domain=QQ))
        assert S.degree_list()==(12,4)
        return S,u,v
    finally:
        q,inv=qa,ia


def _ap_dirty_fourth_clean_fifth_tests(data,old,gs,gv):
    _,_,_,_,e,U,T,m,B,*_=data
    res,u,v=old
    # Full retained old degree before normalization.
    from sympy import Poly, QQ
    terms=Poly(res.as_expr().subs(v,gv),u,domain=QQ).all_coeffs()
    A=[q(int(c.as_numer_denom()[0])*inv(int(c.as_numer_denom()[1]))) for c in terms[::-1]]
    assert len(A)==13 and A[-1]
    Q=u_mu(m)
    def red(f):return divrem(f,A)[1]
    def times0(f,g):return red(mul(f,g))
    ql=red(Q[-1])
    unit=norm(ql,A)
    il=solve(trans([(times0([0]*i+[1],ql)+[0]*12)[:12] for i in range(12)]),[1]+[0]*11)
    Q=[times0(x,il) for x in Q]
    assert Q[-1]==[1]
    redw,plus,times,sc,nm=ap_monic_nested_algebra(A,Q)
    one=[[1]]
    arith=(plus,times,sc,nm,[one],lambda _:[])
    ap,ps,neg,pm,pe,strict,_,_=ap_distinct_outer_polynomials(arith)
    con=lambda x:redw([red(x)])
    lift=lambda A:[con(x) for x in A]
    w=[[],[1]]
    v0=con([gv])
    delta=sc(pe(lift(U),w),-1)
    Tw=pe(lift(T),w)
    Bv=u_eval(B,[gv])
    e0=con(e)
    b1=times(e0,Tw)
    b2=times(times(e0,delta),plus(w,sc(v0,-1)))
    b3=times(con(Bv),delta)
    p0=ap(ap(ps(pm([sc(v0,-1),one],lift(U)),b1),ps(lift(T),b2)),
          ps(pm([w,sc(one,-1)],lift(U)),b3))
    p1=strict(p0)
    p2=strict(p1)
    first=[nm(pe(p1,con([t]))) for t in gs]
    twice=[nm(pe(p2,con([t]))) for t in gs]
    return unit,prod_nonzero(first,5),prod_nonzero(twice,5)


def ap_three_early_fresh_fourth_clean_complement():
    old=_ap_fixed_fourth_clean_fifth_old()
    place(10079,(613,2326,5040,7754,9467))
    data=ap_early_u_frame()
    it=trans([solve([[w**j for j in range(5)] for w in range(5)],
                   [int(i==j) for j in range(5)]) for i in range(5)])
    def clean_fourth(ga,gs,Q,X,U,Jv,fifth):
        A,_=_ap_drop_fifth_polynomials(Q,fifth,U,it)
        B,_=_ap_drop_fifth_polynomials(Q,fifth,[],it)
        return _ap_clean_fourth_dirty_fifth_tests(Q,X,U,Jv,A,ga,gs)+ \
               _ap_clean_fourth_clean_fifth_tests(Q,X,U,Jv,B,gs)
    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        row=[]
        for v in gs:
            if v==1:
                continue
            r=drop_q3_one_frame(data,ga,v,4,outer_client=lambda *args:clean_fourth(ga,gs,*args))
            row.append(r+_ap_dirty_fourth_clean_fifth_tests(data,old,gs,v))
        receipts.append(tuple(prod_nonzero(list(vals),4) for vals in zip(*row)))
    assert len(receipts)==4
    print("Width15 three early distinct outsiders, AP fresh Gaussian fourth clean complements")
    print("Clean fourth/dirty fifth: 16 graph, 64 support, 192 third-clean two-read cuts")
    print("Both clean: 16 graph/16 old first, 64+64 first guards, 192+192 sparse/dense cuts")
    print("Dirty first four/clean fifth: exact resultant 21→12, 16 quartic units, 80+80 probes")
    print("Exact products by noncentral diagonal at p10079:",receipts)


def ap_three_early_repeated_gaussian_fourth():
    from itertools import permutations
    from sympy import Poly, QQ
    res,u,v=_ap_fixed_fourth_clean_fifth_old()
    Q=[-2,1,4]
    assert Poly(res.as_expr().subs(v,1),u,domain=QQ).gcd(Poly(4*u*u+u-2,u,domain=QQ)).degree()==0

    place(10079,(613,2326,5040,7754,9467))
    data=ap_early_u_frame()
    H,k,D3,_,_,U,T,m,B,Ce,Cf,*_=data
    assert scale(u_eval(m,[1]),6)==mul([-2,1],Q)
    E0=u_scale(u_mu(T),[-1])
    F0=u_mu(u_sub([[]]+U,u_scale(T,U[2])))
    s,a,d,mul0,ii,pe0,red,lag,itp,_=q3_drop_ring(Q)
    basis=([1],[0,1])
    sc=lambda x,b:mul0(s(b),x)
    arith=(a,mul0,sc,lambda x:norm(x,Q),basis,lambda x:(x+[0,0])[:2])
    ap,ps,neg,pm,pe,strict,strip,_=ap_distinct_outer_polynomials(arith)
    lift=lambda A:[red(x) for x in A]
    U0=ps(lift(U),ii(red(H)))
    T0=lift(T)
    y,z=[1,1],[1,2]
    Y=pm([sc(y,-1),[1]],[sc(z,-1),[1]])
    X1=[[-1],[1]]
    H0,K3,D0=red(H),red(scale(mul(k,D3),3)),red(D3)
    ce1,cf1=pe(lift(Ce),[1]),pe(lift(Cf),[1])
    assert norm(ce1,Q) and norm(cf1,Q)
    head_lag=lag([[1],y,z])
    it=trans([solve([[w**j for j in range(5)] for w in range(5)],
                   [int(i==j) for j in range(5)]) for i in range(5)])

    def detb(A):
        R=[]
        for pi in permutations(range(len(A))):
            term=mul0(*(A[i][x] for i,x in enumerate(pi)))
            odd=sum(pi[i]>pi[j] for i in range(len(pi)) for j in range(i+1,len(pi)))%2
            R=a(R,sc(term,-1 if odd else 1))
        return R
    def clean_fourth(ga,gs,QQ0,X,F,Jv,fifth):
        A,_=_ap_drop_fifth_polynomials(QQ0,fifth,F,it)
        B,_=_ap_drop_fifth_polynomials(QQ0,fifth,[],it)
        return _ap_clean_fourth_dirty_fifth_tests(QQ0,X,F,Jv,A,ga,gs)+ \
               _ap_clean_fourth_clean_fifth_tests(QQ0,X,F,Jv,B,gs)

    receipts=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(x*inv(ga)) for x in nodes]
        graph,simple,same,live=[],[],[],[]
        for s0 in gs:
            ss=s(s0)
            phi=lambda P:pe(strict(P),ss)
            HT=phi(T0)
            R=phi(pm(X1,U0))
            assert norm(HT,Q) and norm(R,Q)
            Rn=mul0(H0,R)
            ad=mul0(H0,HT)
            an=ap(ps(lift(U),HT),ps(Y,sc(Rn,-1)))
            E=ps(ap(ps(lift(E0),mul0(K3,ad)),pm(lift(Ce),an)),H0)
            F=ap(ps(ap(lift(F0),neg(lift(m))),mul0(K3,ad)),pm(an,ap(lift(Cf),ps(lift(B),D0))))
            cross=ap(ps(E,cf1),ps(F,sc(mul0(H0,ce1),-1)))
            cw=strip(cross,([1],y,z))
            assert len(cw)==2
            w=mul0(sc(cw[0],-1),ii(cw[1]))
            gw=mul0(pe(an,w),ii(ad))
            dw=d(gw,pe(U0,w))
            Ew=pe(E,w)
            c=mul0(H0,ad,ce1,gw,dw,ii(Ew))
            ic,dc=ii(c),ii(d(c,s(half)))
            for X in (HT,R,cw[1],Ew,c,d(c,s(half))):
                graph.append(norm(X,Q))

            p0=ap(ps(T0,sc(R,-1)),ps(pm(X1,U0),HT))
            F1=strict(p0)
            F2=strict(F1)
            assert not pe(F1,ss)
            fit0=itp(head_lag,[mul0(sc(pe(F1,x),-1),ii(pe(U0,x))) for x in ([1],y,z)])
            beta=mul0(d(sc(mul0(pe(F1,[1]),ic),-1),pe(fit0,[1])),dc)
            Z=pm([sc(w,-1),[1]],T0)
            Zm=strict(Z)
            V1=strict(pm([s(-s0),[1]],p0))
            Srow=[pe(p0,ss),[],[],pe(Z,ss)]
            Mrow=[[],pe(V1,ss),pe(F2,ss),pe(Zm,ss)]
            for t in gs:
                if t==s0:
                    continue
                tt=s(t)
                Trow=[pe(A,tt) for A in (F1,V1,F2,Zm)]
                simple.append(norm(d(mul0(Mrow[2],Trow[1]),mul0(Mrow[1],Trow[2])),Q))
                if s0==1:
                    assert Srow[0]==[]
                    continue
                same.append(norm(detb([[row[i] for i in (0,1,3)] for row in (Srow,Mrow,Trow)]),Q))
                for b in gs:
                    if b==1:
                        continue
                    x=s(b)
                    fx=mul0(sc(R,-1),pe(Y,x),ii(HT))
                    gx=a(pe(U0,x),fx)
                    NF=a(pe(F1,x),mul0(gx,a(pe(fit0,x),mul0(beta,fx))))
                    live.append(norm(detb([Srow,Mrow,[[],[],NF,pe(Z,x)],Trow]),Q))
        zero4=drop_q3_one_frame(data,ga,1,4,outer_client=lambda *xs:clean_fourth(ga,gs,*xs),
                               old_override=Q)
        receipts.append(tuple(prod_nonzero(A,n) for A,n in
            ((graph,30),(simple,20),(same,16),(live,64)))+zero4)
    assert len(receipts)==4
    print("Width15 three early distinct outsiders, regular AP repeated Gaussian fourth")
    print("Exact clean-fifth old gcd; 80 simple / 64 live at one / 256 other live")
    print("Four actual clean-fourth quadratic roles: products at p10079:",receipts)


def ap_three_early_repeat5_forms(data,v,leg,phi=None):
    H,k,D,W,e,U,T,m,B,Ce,Cf,Ze,Zf,e2,f2=data
    w=[1,leg]
    bv=u_eval(B,[v])
    betav=add(scale(e,v),mul(U[2],bv))
    Bw=u_eval(B,w)
    E=add(mul(e,u_eval(Ce,w)),mul(mul(Bw,D),bv))
    F=add(mul(e,u_eval(Cf,w)),mul(mul(Bw,D),betav))
    P=sub(mul(u_eval(f2,[v]),E),mul(u_eval(e2,[v]),F))
    factor=mul(mul(mul(e,k),H),D)
    if leg==2:
        factor=mul(factor,H)
    P,rem=divrem(P,factor)
    assert not rem
    if phi is None:
        return E,P
    r0,r1,h=phi(U),phi([[]]+U),phi(T)
    paid=add(mul(mul(e,h),sub(w,[v])),mul(bv,sub(mul(w,r0),r1)))
    if leg==2:
        paid,rem=divrem(paid,H)
        assert not rem
    return P,paid


def ap_three_early_repeat_moduli():
    return ((1,[-4,-6,16,14,-9,1]),(2,[2,1,-8,2]))


def ap_three_early_repeat_exact_degrees():
    global q,inv
    qr,ir=q,inv
    q=lambda a:a
    inv=lambda a:Fraction(1,a)
    try:
        data=ap_early_u_frame(True)
        H,_,_,_,_,_,_,m,B,*_=data
        assert scale(u_eval(m,[1]),6)==mul([-2,1],[-2,1,4])
        for leg,Q in ap_three_early_repeat_moduli():
            assert u_eval(B,[1,leg])==mul(Q,[-1,1] if leg==1 else scale(H,-1))
            assert len(u_eval(u_mu(m),[1,leg]))==8
            for v in range(2,6):
                for j in range(4):
                    def phi(a):
                        return a[j] if j<len(a) else []
                    P,D=ap_three_early_repeat5_forms(data,v,leg,phi)
                    assert (len(P)<=11 and len(D)<=10) if leg==1 else (len(P)<=8 and len(D)<=7)
    finally:
        q,inv=qr,ir


def ap_three_early_repeat4_cuts(data):
    H,k,D,W,e,U,T,m,B,Ce,Cf,*_=data
    d3=scale(mul(k,D),3)
    E0=u_scale(u_mu(T),[-1])
    F0=u_mu(u_sub([[]]+U,u_scale(T,U[2])))
    m2,H_T=u_mu(m),u_mu(T)
    R0,R1=u_mu(U),u_mu([[]]+U)
    out=[]
    for leg,Q in ap_three_early_repeat_moduli():
        v=[1,leg]
        ec,fc=u_eval(Ce,v),u_eval(Cf,v)
        guards=[norm(g,Q) for g in (H,k,D,e)]
        assert all(guards)
        clean4,dirty5,clean5,old1,first=[],[],[],[],[]
        for ga in nodes:
            if ga==half:
                continue
            gs=[q(x*inv(ga)) for x in nodes]
            for w in gs:
                Uw,mw,Bw=u_eval(U,[w]),u_eval(m,[w]),u_eval(B,[w])
                A0,A1=mul(d3,u_eval(E0,[w])),u_eval(Ce,[w])
                F0w=mul(d3,sub(u_eval(F0,[w]),mul(v,mw)))
                F1=add(u_eval(Cf,[w]),mul(mul(v,D),Bw))
                P0=sub(mul(fc,A0),mul(ec,F0w))
                P1=sub(mul(fc,A1),mul(ec,F1))
                clean4.append(norm(P0,Q))
                if w!=1:
                    dirty5.append(norm(add(mul(H,P0),mul(Uw,P1)),Q))
                clean5.append(norm(u_eval(m2,[w]),Q))
                for s in gs:
                    h=u_eval(H_T,[s])
                    if w==1:
                        old1.append(norm(h,Q))
                        continue
                    B0=mul(sub([w],v),h)
                    L0=sub(mul(u_eval(T,[w]),sub(u_eval(R1,[s]),mul(v,u_eval(R0,[s])))),mul(B0,Uw))
                    L1=mul(H,B0)
                    first.append(norm(sub(mul(P0,L1),mul(P1,L0)),Q))
        out.append((tuple(guards),tuple(prod_nonzero(xs,n) for xs,n in
                    ((clean4,20),(dirty5,16),(clean5,20),(old1,20),(first,80)))))
    return out


def ap_three_early_repeat5_cuts(data):
    H,k,D,W,e,U,T,m,B,Ce,Cf,*_=data
    Q2=[q(-2),1,4]
    g30,g3,g4=[],[],[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(x*inv(ga)) for x in nodes]
        for v in gs:
            for kind,bank in ((3,g3),(4,g4)):
                b,xs=drop_q3_one_frame(data,ga,v,kind,repeat_outside=True)
                if b is not None:
                    g30.append(b)
                bank.extend(xs)
    local=tuple(prod_nonzero(xs,n) for xs,n in ((g30,4),(g3,32),(g4,40)))
    receipts=[]
    for leg in (1,2):
        w=[1,leg]
        eq=u_eval(u_mu(m),w)
        assert len(eq)==8 and eq[-1]
        cross=sub(mul(u_eval(Cf,[1]),u_eval(Ce,w)),
                  mul(u_eval(Ce,[1]),add(u_eval(Cf,w),mul(D,u_eval(B,w)))))
        one=norm(cross,Q2)
        assert one
        clean,first=[],[]
        for ga in nodes:
            if ga==half:
                continue
            gs=[q(x*inv(ga)) for x in nodes]
            for v in gs:
                if v==1:
                    continue
                E,_=ap_three_early_repeat5_forms(data,v,leg)
                clean.append(norm(E,eq))
                for s in gs:
                    P,G=ap_three_early_repeat5_forms(data,v,leg,lambda a:u_eval(u_mu(a),[s]))
                    assert (len(P),len(G))==((11,10) if leg==1 else (8,7))
                    first.append(norm(P,G))
        receipts.append((one,prod_nonzero(clean,16),prod_nonzero(first,80)))
    return local,receipts


def ap_three_early_lost_u1_cuts():
    place(211,(55,82,106,130,157))
    T=[q(-6),11,q(-6),1]
    mT,J=mu(T),[q(-3),3,q(-half)]
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(z*inv(ga)) for z in nodes]
        clean,first=[],[]
        for w in gs:
            clean.append(q(ev(mT,w)+w*ev(J,w)))
            if w==1:
                continue
            p3=sub(scale([0,-2,1],q(4*w-15)),scale(T,q(w-4)))
            first.extend(q(ev(mu(p3),s)) for s in gs)
        receipt.append((prod_nonzero(clean,5),prod_nonzero(first,20)))
    assert len(receipt)==4
    return receipt


def ap_three_distinct_lost_degree():
    from itertools import permutations
    place(10079,(613,2326,5040,7754,9467))
    T=[-15,23,-9,1]
    C=[-10,42,-15,1]
    Q=[2,-4,1]
    A,B=mu([-1,1]),mu(T)
    D4=mul(T,[-7,1])
    MD=mu(D4)
    V=[[q(a**k) for k in range(4)] for a in (1,3,5,7)]
    V3=[[1,a,q(a*a)] for a in (1,3,5)]

    # Formal exterior fifth w in the fixed monic cubic, for the binary case.
    D=[[0,1],[q(-1),q(-1)],[1]]
    models=[D,[[]]+D,[[],[]]+D]
    H=[[]]*4
    for i,F in enumerate(D):
        H[i]=add(H[i],mul(F,[q(-8),1]))
        H[i+1]=add(H[i+1],F)
    H1=probe_at(H,1,0)
    R1=[probe_at(F,1,0) for F in models]
    def det_poly3(M):
        y=[]
        for perm in permutations(range(3)):
            term=mul(mul(M[0][perm[0]],M[1][perm[1]]),M[2][perm[2]])
            odd=sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))%2
            y=add(y,scale(term,-1 if odd else 1))
        return y

    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        gs=[q(a*inv(ga)) for a in nodes]
        Pg=[q(c*ga**i) for i,c in enumerate(P)]
        dirty_fit=solve(V,[q(ev(Pg,a)) for a in (1,3,5,7)])
        guards=[q((s-7)*ev(A,s)) for s in gs]
        nonbinary,repeat_one,live,dirty_support,dirty_cross=[],[],[],[],[]
        clean_basic,clean_sparse,clean_dense=[],[],[]
        for s in gs:
            a,b=q(ev(A,s)),q(ev(B,s))
            d=q(29*a-b)
            w=q((95*a-7*b)*inv(d))
            L=q(29*w-95)
            qa=q(ev(Q,w))
            fw=q(-(w-7)*(w-5)*(w-3)*inv(2*L))
            c=q(-(half+fw)*inv(qa))
            guards.append(q(d*L*qa*c*(c-half)))
            f=add(scale([-1,1],L),scale(T,7-w))
            F1=mu(f)
            F2=mu(F1)
            assert not q(ev(F1,s))
            U1=mu(mul([-s,1],f))
            Z=mul([-w,1],T)
            J=mu(Z)
            a_s=[q(ev(F,s)) for F in (f,Z)]
            T_s=[q(ev(F,s)) for F in (U1,F2,J)]
            Qfit=solve(V3,[q(-2*ev(F1,z)) for z in (1,3,5)])
            beta=q((-ev(F1,1)*inv(c)-ev(Qfit,1))*inv(c-half))
            for t in gs:
                if t==s:
                    continue
                S_t=[q(ev(F,t)) for F in (F1,U1,F2,J)]
                nonbinary.append(q(T_s[1]*S_t[1]-T_s[0]*S_t[2]))
                if s==1:
                    assert a_s==[0,0]  # there can be no live dirty NF read
                    continue
                repeat_one.append(det([[a_s[0],0,a_s[1]],[0,T_s[0],T_s[2]],
                                       [S_t[0],S_t[1],S_t[3]]]))
                for a in gs:
                    if a==1:
                        continue
                    fa=q((7-w)*ev(T,a)*inv(2*L*(a-1)))
                    ng=q(ev(F1,a)+(half+fa)*(ev(Qfit,a)+beta*fa))
                    live.append(det([[a_s[0],0,0,a_s[1]],[0,*T_s],
                                     [0,0,ng,q(ev(Z,a))],S_t]))

        for t in gs:
            if t==1:
                continue
            # If every exterior is dirty, the Gaussian hull has a dirty cubic fit.
            dirty_support.append(q(ev(dirty_fit,t)))
            jt=q(half*ev(Q,t))
            Mh=mu(scale(mul([-1,1],[-t,1]),-half))
            h0,h1=q(2*ev(Mh,1)),q(-ev(Mh,t)*inv(jt))
            d0,d1=q(2*ev(MD,1)),q(-ev(MD,t)*inv(jt))
            d=q((t-3)*(t-5)*(t-7))

            pt=[eval_model(F,t) for F in models]
            Rt=[probe_at(F,t,0) for F in models]
            Ht=probe_at(H,t,0)
            clean_basic.extend((norm(Rt[0],C),norm(Ht,C)))
            for r in gs:
                if r in (1,t):
                    continue
                lh=q(h0+(h1-h0)*(r-1)*inv(t-1))
                ld=q(d0+(d1-d0)*(r-1)*inv(t-1)+d)
                dM=q(ev(MD,r)-d*ev(Q,r)*half)
                dirty_cross.append(q(ev(Mh,r)*ld-dM*lh))

                Rr=[probe_at(F,r,0) for F in models]
                clean_sparse.append(norm(det_poly3([pt,Rt,Rr]),C))
                row=[add(scale(mul(Ht,a),t-r),scale(mul(H1,b),r-1))
                     for a,b in zip(R1,Rt)]
                clean_dense.append(norm(det_poly3([pt,row,Rr]),C))
        receipt.append(tuple(prod_nonzero(a,n) for a,n in
            ((guards,10),(nonbinary,20),(repeat_one,16),(live,64),
             (dirty_support,4),(dirty_cross,12),(clean_basic,8),
             (clean_sparse,12),(clean_dense,12))))
    assert len(receipt)==4
    units=prod_nonzero([norm(H1,C)],1)
    print("Width15 three early distinct outsiders, nonzero-kappa AP lost degree: p10079")
    print("Nonbinary 80/64/256, binary all exterior dirty 16/48, clean exterior 32/48/48")
    print("Actual grade-three clean-model unit and products by Gauss diagonal:",units,receipt)


def double_single_both_early_ap_repeat():
    ap_three_early_repeat_exact_degrees()
    place(1000033,(264181,457184,500017,542850,735853))
    data=ap_early_u_frame()
    four=ap_three_early_repeat4_cuts(data)
    local,five=ap_three_early_repeat5_cuts(data)
    print("Width15 both early labels and a third early outsider: nonzero-kappa AP")
    print("Repeated fourth, two moduli: 4 guards each and 20/16/20/20/80 cuts:",four)
    print("Repeated fifth local 4/32/40 drop cuts:",local)
    print("Repeated fifth, v=1 and 16/80 other cuts each:",five)
    print("Lost u=1 repeat fourth, 20 clean and 80 proper p211:",ap_three_early_lost_u1_cuts())


def ap_both_early_drop_guards():
    place(1000033,(264181,457184,500017,542850,735853))
    data=ap_early_u_frame()
    g3,g4,b,clean5=[],[],[],[]
    m=data[7]
    U=data[5]
    mm,Xm=u_mu(m),u_mu([[]]+U)
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        for v in gs:
            for k,bank in ((3,g3),(4,g4)):
                b0,cuts=drop_q3_one_frame(data,ga,v,k)
                if b0 is not None:
                    b.append(b0)
                bank.extend(cuts)
            for w in gs:
                A=u_eval(mm,[w])
                B=u_eval(m,[1]) if v==w==1 else sub(scale(u_eval(m,[w]),v),u_eval(Xm,[w]))
                assert len(A)==len(B)==4
                h=gcd_poly(A,B)
                assert len(h)==1
                clean5.append(h[0])
    print("Width15 both-early AP drop guards: 5 repeated-fourth, 160/200/125 exact cuts at p1000033")
    print("Exact repeated-fourth/clean-third/clean-fourth/clean-fifth products:",
          tuple(prod_nonzero(a,n) for a,n in ((b,5),(g3,160),(g4,200),(clean5,125))))


def ap_both_early_lost_degree():
    place(10079,(613,2326,5040,7754,9467))
    T=[-15,23,-9,1]
    grid,defect,clean,lead,first,second=[],[],[],[],[],[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        for w in gs:
            grid.append(q(w-7))
            defect.append(q(ev([2,-4,1],w)))
            if w==1:
                continue
            clean.append(q(ev([-10,42,-15,1],w)))
            lead.append(q(29*w-95))
            P0=sub(scale([-1,1],q(29*w-95)),scale(T,q(w-7)))
            F=mu(P0)
            G=mu(F)
            first.extend(q(ev(F,t)) for t in gs)
            second.extend(q(ev(G,t)) for t in gs)
    receipt=tuple(prod_nonzero(a,n) for a,n in zip(
        (grid,defect,clean,lead,first,second),(25,25,20,20,100,100)))
    print("Width15 both-early nonzero-kappa AP, lost degree u=2: p10079")
    print("25/25 first-change, 20/20 fifth, 100/100 true paid probes:",receipt)


def ap_early_repeat_raw(data,v,old):
    H,k,D,W,e,U,T,m,B,Ce,Cf,Ze,Zf,e2,f2=data
    bn=u_eval(B,[v])
    beta=add(scale(e,v),mul(U[2],bn))
    evv,fvv=u_eval(e2,[v]),u_eval(f2,[v])
    if old:
        z1=mul(D,u_eval(B,[1]))
        er=add(mul(e,u_eval(Ce,[1])),mul(z1,bn))
        fr=add(mul(e,u_eval(Cf,[1])),mul(z1,beta))
    else:
        er=sub(mul(D,bn),u_eval(Ze,[v]))
        fr=sub(mul(D,beta),u_eval(Zf,[v]))
    return sub(mul(fvv,er),mul(evv,fr))

def ap_early_repeat_other(data,v,phi,old):
    H,k,D,W,e,U,T,m,B,*_=data
    r0,r1,hh=phi(U),phi([[]]+U),phi(T)
    if old:
        bn=u_eval(B,[v])
        return add(scale(mul(e,hh),1-v),mul(bn,sub(r0,r1)))
    return sub(r1,scale(r0,v))

def ap_repeat_clear(data,v,phi,old):
    H,k,D,W,*_=data
    clear=mul([0,0,0]+W,mul(H,mul(D,k)))
    L=ap_early_repeat_raw(data,v,old)
    G=ap_early_repeat_other(data,v,phi,old)
    if old:
        clear=mul(clear,k)
        G,rem=divrem(G,k)
        assert not rem
    Q,rem=divrem(L,clear)
    assert not rem
    return Q,G

def ap_repeat_exact_degrees():
    global q,inv
    qr,ir=q,inv
    q=lambda a:a
    inv=lambda a:Fraction(1,a)
    try:
        data=ap_early_u_frame()
        assert scale(u_eval(data[7],[1]),6)==mul([-2,1],[-2,1,4])
        for v in range(2,6):
            for i in range(4):
                def phi(a):return a[i] if i<len(a) else []
                for old in (False,True):
                    L,G=ap_repeat_clear(data,v,phi,old)
                    cap=6 if old else 3
                    assert len(L)<=cap+1 and len(G)<=cap+1
    finally:
        q,inv=qr,ir

def ap_both_early_regular_repeats():
    ap_repeat_exact_degrees()
    place(1000033,(264181,457184,500017,542850,735853))
    data=ap_early_u_frame()
    H,k,D,_,_,U,T,m,B,Ce,Cf,*_=data
    Q=[-2,1,4]
    E0=u_scale(u_mu(T),[-1])
    F0=u_mu(u_sub([[]]+U,u_scale(T,U[2])))
    ce1,cf1=u_eval(Ce,[1]),u_eval(Cf,[1])
    fixed=[norm(ce1,Q),norm(cf1,Q)]
    assert all(fixed) and all(norm(a,Q) for a in (H,k,D))
    oldcuts,repeatcuts,guards,fresh=[],[],[],[]
    for ga in nodes:
        gs=[q(x*inv(ga)) for x in nodes]
        for v in gs:
            if v==1:
                continue
            for s in gs:
                for r in (1,2):
                    def phi(a):
                        for _ in range(r):
                            a=u_mu(a)
                        return u_eval(a,[s])
                    for old,bank in ((False,repeatcuts),(True,oldcuts)):
                        L,G=ap_repeat_clear(data,v,phi,old)
                        size=7 if old else 4
                        assert len(L)==len(G)==size
                        g=gcd_poly(L,G)
                        assert len(g)==1
                        bank.append(g[0])
        for w in gs:
            if w==1:
                continue
            Tw,Uw=u_eval(T,[w]),u_eval(U,[w])
            Ev,Fv,Bv,mv=u_eval(E0,[w]),u_eval(F0,[w]),u_eval(B,[w]),u_eval(m,[w])
            cv,fv=u_eval(Ce,[w]),u_eval(Cf,[w])
            k3=scale(mul(k,D),3)
            for s in gs:
                for r in (1,2):
                    def phi(a):
                        for _ in range(r):
                            a=u_mu(a)
                        return u_eval(a,[s])
                    R=sub(phi([[]]+U),phi(U))
                    D0=scale(phi(T),w-1)
                    an=sub(mul(D0,Uw),mul(Tw,R))
                    ad=mul(H,D0)
                    E=mul(H,add(mul(mul(k3,ad),Ev),mul(cv,an)))
                    F=add(mul(mul(k3,ad),sub(Fv,mv)),mul(an,add(fv,mul(D,Bv))))
                    guards.append(norm(D0,Q))
                    fresh.append(norm(sub(mul(cf1,E),mul(mul(H,ce1),F)),Q))
    print("Width15 both-early AP regular repeats: exact degree and two-root guards at p1000033")
    print("200/200 regular repeat pairs, double-1, 200/200 repeated fourth probes:",
          tuple(prod_nonzero(a,200) for a in (oldcuts,repeatcuts)),
          tuple(fixed),tuple(prod_nonzero(a,200) for a in (guards,fresh)))


def reflected_same_clock_units(ga,m,Q):
    invga=inv(ga)
    zeta=[invga,q(-1)]
    rivals=[norm(sub(zeta,[w]),Q)
            for r in (q(u*invga) for u in nodes if u!=ga)
            for w in (q((1+r)*half),q(2*r-1),q(4-r))]
    H=norm(compose([-2,1,4,-1],sub(zeta,[1])),Q)
    response=norm(compose(m,zeta),Q)
    return rivals,H,response

def three_same_outsiders():
    rev3,dead3,rev4,dead4=[],[],[],[]
    def one_early(ga,m,Q):
        rivals,H,response=reflected_same_clock_units(ga,m,Q)
        rev3.extend(rivals)
        dead3.append(H)
        rev4.append(response)
    def two_early(ga,U,Q):
        dead4.append(norm(reflected_fourth_raw_polynomial(ga,U),Q))
    repeated_late_probes(one_early)
    slot45_same_outsider(two_early)
    print("Width15 three physical outsiders on one numerical clock: p2617")
    print("336 reverse third, 28 raw third, 28 reverse fourth, 4 raw fourth:",
          tuple(prod_nonzero(a,n) for a,n in
                zip((rev3,dead3,rev4,dead4),(336,28,28,4))))

def many_same_outsiders():
    rev3,dead3,rev4,probe6=[],[],[],[]
    def two_early(ga,U,Q):
        _,_,_,frame_U,m,_,_,_,_=three_frame((ga,half,q(1-ga)),True)
        assert U==frame_U
        rivals,H,response=reflected_same_clock_units(ga,m,Q)
        rev3.extend(rivals)
        dead3.append(H)
        rev4.append(response)
        v=[0,1]
        p3=[sub([([0]+U)[j]],scale(v,(U+[0])[j])) for j in range(4)]
        probe6.append(norm(polynomial_probe(p3,v,0),Q))
    slot45_same_outsider(two_early)
    print("Width15 at least four physical outsiders on one numerical clock: p2617")
    print("48 reverse third, 4 raw third, 4 reverse fourth, 4 clean-sixth:",
          tuple(prod_nonzero(a,n) for a,n in
                zip((rev3,dead3,rev4,probe6),(48,4,4,4))))


def raw_fourth_one_active_outside():
    place(1579,(403,772,790,808,1177))
    products=[]
    for arithmetic in (False,True):
        for slot in range(3):
            values=[]
            for frame in early_frames(arithmetic,slot):
                _,xs,_,U,_,_,gs,_,_=three_frame(frame,arithmetic)
                u=q(xs[1]-1)
                k=q(1+2*u-u*u)
                for t in gs:
                    values.append(q((t-1-k*U[1])*(U[2]-3*half)
                                    +k*U[2]*(t+1+U[1])))
            products.append(prod_nonzero(values,80 if arithmetic else 100))
    assert len(products)==6
    print("Width15 raw dead fourth, one active outside in the reverse triple: p1579")
    print("300 STAR / 240 AP Gaussian fourth affine guards:",products)


def double_single_outsider_early_census():
    raw_fourth_one_active_outside()
    products=[]
    def two_early(ga,U,Q):
        # The old literal pulse has scalar model (X-v) U(X) in the v-module.
        # Evaluate mu^2(XU)-v*mu^2(U) directly in that same module.
        XU=[[0]]+[[c] for c in U]
        plain=[[c] for c in U]
        prods=[]
        for z in nodes:
            t=q(z*inv(ga))
            shifted=twice_probe(XU,t)
            base=twice_probe(plain,t)
            prods.append(norm(sub(shifted,mul([0,1],base)),Q))
        products.append(prod_nonzero(prods,5))
    slot45_same_outsider(two_early)
    assert len(products)==4
    print("20 twice-strict repeated-early quadratic norms at p2617:",products)



def double_single_outsider_dead_fourth():
    place(2617,(41,1098,1309,1520,2577))
    ingress=[[],[],[],[]]
    late=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,U,m,gs,_,_,B,T,eta,_,_,_,_,e0,f0,affine=data
        # The actual raw determinant is -(3/2)*kappa*B(gamma^-1-X).
        D=reflected_fourth_raw_polynomial(ga,U)
        u=q(half*inv(ga)-1)
        k=q(1+2*u-u*u)
        assert len(B)==len(D)==2 and D[1] and k
        assert D==scale(compose(B,[inv(ga),q(-1)]),q(-3*half*k))
        a=q(-D[0]*inv(D[1]))
        assert a not in gs and all(q(ev(F,a)) for F in (m,B,T))
        # The first diagonal is Gaussian; i=1,2 means physical slot 2 or 3.
        for progression in (False,True):
            for i in (1,2):
                for frame in early_frames(progression,i):
                    if frame[0]!=ga:
                        continue
                    # If alpha occupies this early slot, the other outside is later.
                    ingress[0].append(q(ga*a-frame[i]))
                    # If beta occupies it, alpha is the fourth or fifth clock.
                    four=fifth_rows(frame,progression,fourth_mesh=[a])
                    five=fifth_rows(frame,progression,fifth_mesh=[a])
                    assert len(four)==1 and len(four[0][2])==5
                    assert len(five)==3 and all(len(row[2])==1 for row in five)
                    ingress[1].extend(four[0][2])
                    ingress[2].extend(row[2][0] for row in five)
                b=q((2*a-1 if i==1 else (1+a)*half) if progression else 4-a)
                frame=[ga,q(ga*a),q(ga*b)] if i==1 else [ga,q(ga*b),q(ga*a)]
                assert len(set(frame))==3 and all(z not in nodes for z in frame[1:])
                rows=fifth_rows(frame,progression)
                assert len(rows)==4 and all(len(row[2])==5 for row in rows)
                ingress[3].extend(x for _,_,row in rows for x in row)
        # If the two outsiders are fourth/fifth and g4=0, alpha cannot be fourth.
        # The true rank-three product relation forces g5=0 or U(alpha).
        assert len(m)==4 and m[-1]
        fourth_clean=[]
        for c in (0,q(ev(U,a))):
            A,C=affine(a,c)
            fourth_clean.append(norm(sub(mul(e0,C),mul(f0,A)),m))
        # At a clean fifth with dirty fourth, the true quartic is mu(m)(w)
        # and the exact clock graph is v*m(w)=mu(XU)(w).
        Q=mu(m)
        assert len(Q)==5 and Q[-1]
        fifth_clean=[q(ev(Q,a)),norm(sub(scale(m,a),mu([0]+U)),Q)]
        # With both dirty, one of the first/twice-strict Gaussian reads is paid.
        fit=ap_paid_model(data)
        regular=[]
        for v,w,d in (([a],[0,1],2),([0,1],[a],5)):
            for power in (1,2):
                for t in gs:
                    C,E,F=ap_paid_cut(data,fit,v,w,t,power,d,formal=True)
                    assert C and all(len(R)<=d+1 for R in (E,F))
                    regular.append(padded_syl(E,F,d,d))
        late.append(tuple(prod_nonzero(xs,n)
                          for xs,n in ((fourth_clean,2),(fifth_clean,2),(regular,20))))
    assert len(late)==4
    print("Width15 double+singleton dead fourth-last outside: fixed raw clock p2617")
    print("56/280/168/320 exact early comparisons:",
          tuple(prod_nonzero(xs,n) for xs,n in zip(ingress,(56,280,168,320))))
    print("8/8/80 both-late clean4/clean5/regular products by diagonal:",late)


def double_single_gaussian_endpoints():
    place(1579,(403,772,790,808,1177))
    cuts=[[],[],[],[],[]]
    for arithmetic in (False,True):
        count=0
        for frame in early_frames(arithmetic,0):
            count+=1
            ga=frame[0]
            assert ga and ga not in nodes and q(1-ga) not in nodes
            w=q(inv(ga)-1)
            u=q(w-1)
            cuts[0].append(q(1+2*u-u*u))
            cuts[1].extend(q(5*ga-1-x) for x in nodes)
            u=q(half*inv(ga)-1)
            H=q(-2+u+4*u*u-u**3)
            cuts[2].append(q(H*(1+4*u-4*u*u)+4*u*u*(3*u-2)))
            _,_,_,_,m,_,_,_,_=three_frame(frame,arithmetic)
            cuts[3].append(ev(m,w))
            # If alpha is fifth, all four predecessors were solved before its clean read.
            n=0
            for ga0,_,_,x4,_,x3,_,V,_,_,_ in fourth_frames(frame,arithmetic):
                n+=1
                assert ga0==ga and w not in x4
                tap=solve(trans(V),[w-1,w*w*half-w,w**3*inv(3)-w*w,0])
                cuts[4].append(q(dot(tap,x3)+w**3-w**4*inv(4)))
            assert n==3
        assert count==(16 if arithmetic else 20)
    print("Width15 double/single: no outside physical first clock at p1579")
    print("Clean alpha in slots 2, 3 STAR/AP, 4, 5 (36/180/36/36/108):",
          tuple(prod_nonzero(a,n) for a,n in zip(cuts,(36,180,36,36,108))))



def double_single_outsider_both_late_all_dirty():
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,U,m,gs,_,_,B,_,eta,*_=data
        _,_,Ze,Zf,_,_=ap_paid_model(data)
        assert len(Ze)<=2 and len(Zf)<=2
        R1=mu([0]+U)
        units,checks=[],[]
        for s in gs:
            r0=q(ev(m,s))
            assert r0
            v=q(ev(R1,s)*inv(r0))
            b=q(ev(B,v))
            units.append(r0)
            checks.append(padded_syl(sub(Ze,[b]),
                                     sub(Zf,[q(eta*v+U[2]*b)]),1,1))
        receipt.append((prod_nonzero(units,5),prod_nonzero(checks,5)))
    assert len(receipt)==4
    print("Width15 double+singleton both late all dirty: paid r=0 at p10079")
    print("20 first-probe units and 20 affine determinants by diagonal:",receipt)


def double_single_active_alpha_terminal_triple():
    place(1579,(403,772,790,808,1177))
    frames={ga:[] for ga in nodes}
    for arithmetic in (False,True):
        for slot in (1,2):
            frames0=list(early_frames(arithmetic,slot))
            assert len(frames0)==(16 if arithmetic else 20)
            for frame in frames0:
                frames[frame[0]].append((arithmetic,slot,frame))
    cuts=[[],[],[],[],[]]
    for ga,roles in frames.items():
        one_early=[]
        for arithmetic,_,frame in roles:
            _,_,_,_,m,_,_,_,_=three_frame(frame,arithmetic)
            one_early.append((m,mu(m)))
        both_late=None
        if ga!=half:
            _,U,m,_,_,_,_,_,_,_,_,_,_,_,_,_=late_model(ga)
            assert len(m)==4 and m[-1]
            both_late=m,mu(m),mu([0]+U)
        for _,slot,frame in roles:
            # Both physical windows have the same candidate set, not necessarily the same frame.
            assert q(1-frame[slot]) not in nodes
            w=q((1-frame[slot])*inv(ga))
            s=q(w-1)
            cuts[0].append(q(1+2*s-s*s))
            u=q(s*half)
            H=q(-2+u+4*u*u-u**3)
            cuts[1].append(q(H*(1+4*u-4*u*u)+4*u*u*(3*u-2)))
            for m,Q in one_early:
                cuts[2].append(ev(m,w))
                cuts[3].append(ev(Q,w))
            if both_late is not None:
                m,Q,R=both_late
                mw,qw,rw=ev(m,w),ev(Q,w),ev(R,w)
                cuts[2].append(mw)
                cuts[3].append(qw)
                cuts[4].append(norm(sub(mul(Q,[rw,q(-mw)]),scale(R,qw)),m))
    print("Width15 double/single: no active alpha at row 13 or 14, p1579")
    print("Slot2/3 STAR, 3 AP, 4 clean, 5 clean with dirty/clean fourth",
          "(72/72/1096/1096/56):",
          tuple(prod_nonzero(a,n) for a,n in zip(cuts,(72,72,1096,1096,56))))



def double_single_outsider_both_late_clean_fifth():
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,_,m,*_=data
        Q,v_num,f=late_ap_clean_fifth_model(data)
        unit=norm(m,Q)
        assert unit
        # Compute m^4 (mu p)(v_num/m) in the old quartic coefficient algebra.
        f_mu=[sub(x,y) for x,y in zip([[]]+[scale(c,inv(j+1))
                                           for j,c in enumerate(f)],f+[[]])]
        value=module_homogeneous_eval(f_mu,v_num,m,Q)
        read=norm(value,Q)
        assert read
        receipt.append((unit,read))
    assert len(receipt)==4
    print("Width15 double+singleton both late dirty fourth/clean fifth: p10079")
    print("4 existing graph units and 4 clean repeated-fourth probes:",receipt)


def module_homogeneous_eval(coeffs,num,den,modulus):
    # den^n times evaluation at num/den, without division in the coefficient algebra.
    assert coeffs
    value,power=coeffs[-1],[1]
    for c in reversed(coeffs[:-1]):
        power=divrem(mul(power,den),modulus)[1]
        value=divrem(add(mul(value,num),mul(c,power)),modulus)[1]
    return value


def double_single_clean_fourth_beta():
    place(10079,(613,2326,5040,7754,9467))
    receipt=[]
    for ga in nodes:
        if ga==half:
            continue
        data=late_model(ga)
        _,U,m,gs,_,_,B,T,eta,_,_,_,_,e0,_,_=data
        _,_,Ze,_,_,_=ap_paid_model(data)
        assert 1<=len(Ze)<=2 and len(m)==4 and m[-1]
        # True fifth profile gives D(v)*w=R(v) modulo the clean-fourth cubic.
        D=add(scale(U,(Ze+[0])[1]),scale(e0,eta))
        R=add(mul(U,sub(B,[Ze[0]])),scale(mul(e0,[2,1]),eta))
        def red(f):
            return divrem(f,m)[1]
        def outside_factor(P0):
            return [red(sub(mul(D,a),mul(R,b))) for a,b in zip([[]]+P0,P0+[[]])]
        v=[0,1]
        p3=[[q(-U[j-1]) if j else 0,(U+[0])[j]] for j in range(4)]
        I_v=red(polynomial_probe(p3,v,0))
        p_mu=[sub(a,b) for a,b in zip([[]]+[scale(c,inv(j+1))
                                           for j,c in enumerate(p3)],p3+[[]])]
        I_w=module_homogeneous_eval(p_mu,R,D,m)
        mesh=[q(a*ga**j) for j,a in enumerate(P)]
        P_v=red(mesh)
        P_w=module_homogeneous_eval([[a] for a in mesh],R,D,m)
        contrast=red(sub(mul(mul(P_v,I_w),D),mul(P_w,I_v)))
        guards=[norm(D,m),norm(I_v,m),norm(contrast,m)]
        assert all(guards)
        first,second=[],[]
        for s in gs:
            first.append(norm(probe_at(outside_factor(p3),s,0),m))
            Us,Ts=q(ev(U,s)),q(ev(T,s))
            A=red(mul([s,-1],scale(U,Us)))
            L0=red(sub(scale(T,q(s*Us)),mul(v,scale(U,Ts))))
            L1=red(sub(scale(U,Ts),scale(T,Us)))
            lifted=[red(sub(sub(scale(A,T[j]),scale(L0,(U+[0])[j])),
                            scale(L1,U[j-1] if j else 0))) for j in range(4)]
            F=outside_factor(lifted)
            second.extend(norm(probe_at(F,t,0),m) for t in gs if t!=s)
        receipt.append(tuple(guards)+(prod_nonzero(first,5),prod_nonzero(second,20)))
    assert len(receipt)==4
    print("Width15 double+singleton clean fourth singleton/dirty fifth double: p10079")
    print("4/4/4 graph/read/contrast units and 20/80 actual Gaussian probes:",receipt)



def five_dirty_pairs_nonquadratic_clean_rank():
    from itertools import combinations, permutations

    place(10079,(613,2326,5040,7754,9467))
    J={}
    weights={}
    for y in nodes:
        Q=[1]
        for z in nodes:
            if z!=y:
                Q=mul(Q,[q(-z),1])
        Q=[0]+[q(c*inv((i+1)*ev(Q,y))) for i,c in enumerate(Q)]
        weights[y]=q(ev(Q,1))
        for x in nodes:
            J[x,y]=q(ev(Q,x))
    assert all(weights.values()) and all(J[x,y] for x in nodes for y in nodes if x!=y)

    def exps(d,n=5):
        if n==1:
            return [(d,)]
        return [(j,)+other for j in range(d+1) for other in exps(d-j,n-1)]

    def exponent(i,j):
        return tuple(int(k==i)+int(k==j) for k in range(5))

    columns={s:i for i,s in enumerate(exps(4))}
    multipliers=exps(2)
    assert len(columns)==70 and len(multipliers)==15
    roles=tuple(combinations(range(5),3))

    def rank4(T):
        pivots={}
        for i,j,k in roles:
            form=((exponent(i,k),T[i][k]),(exponent(i,j),q(-T[i][j])),
                  (exponent(j,k),q(-T[j][k])),(exponent(j,j),T[j][j]))
            for m in multipliers:
                A=[0]*70
                for e,c in form:
                    A[columns[tuple(x+y for x,y in zip(e,m))]]=c
                for n,a in enumerate(A):
                    if not a:
                        continue
                    if n not in pivots:
                        ia=inv(a)
                        pivots[n]=[q(t*ia) for t in A]
                        break
                    B=pivots[n]
                    for l in range(n+1,70):
                        A[l]=q(A[l]-a*B[l])
                    A[n]=0
        return len(pivots)

    leaders,diags=[],[]
    for o in permutations(nodes):
        T=[[q(-weights[x]*J[x,y]) for y in o] for x in o]
        R=[t[2:5] for t in T[:3]]
        D=det(R)
        R[2][0]=q(R[2][0]+weights[o[2]])
        leading=q(det(R)-D)
        leaders.append(leading)
        gamma=q(-D*inv(leading))
        for i,x in enumerate(o):
            T[i][i]=q(T[i][i]+gamma*weights[x])
            diags.append(T[i][i])
        assert rank4(T)==64
    print("Width15 five weighted dirty pairs: nonquadratic defect and actual clean rank")
    print("p10079: 120 upper-corner units, 600 diagonal units, 120 degree-four ranks 64/70:",
          (prod_nonzero(leaders,120),prod_nonzero(diags,600)))


def seven_weighted_dirty_one_clean_head():
    place(211,(55,82,106,130,157))
    H,k,D,*_=ap_early_u_frame()
    radau,graph,dirty=[],[],[]
    for a in nodes:
        L=[1]
        for z in nodes:
            if z!=a:
                L=mul(L,[q(-z),1])
        w=q(sum(c*inv(j+1) for j,c in enumerate(L))*inv(ev(L,a)))
        v=q(2*a*inv(w))
        radau.append(q(9*w-2*a))
        phi=lambda F:u_eval(u_mu(F),[v])
        for ap in (False,True):
            X=([1],[1,1],[1,2] if ap else [3,q(-1)])
            factors=[[scale(x,-1),[1]] for x in X]
            T=u_mul(u_mul(factors[0],factors[1]),factors[2])
            f3,f4=phi(T),phi([[]]+T)
            assert len(f3)==len(f4)==3 and len(gcd_poly(f3,f4))==1
            graph.extend((f3[-1],f4[-1]))
            G=(H,mul(k,H),scale(mul(k,D),-1)) if ap else ([1],k,k)
            row=[]
            for i in range(3):
                Q=u_mul(factors[(i+1)%3],factors[(i+2)%3])
                A=sub(mul(f3,phi([[]]+Q)),mul(f4,phi(Q)))
                row.append(mul(G[i],A))
            A,B=sub(row[0],row[1]),sub(row[0],row[2])
            if ap:
                assert A and B and A[0]==B[0]==0
                A,B=A[1:],B[1:]
            assert len(A)==len(B)==(7 if ap else 5) and len(gcd_poly(A,B))==1
            dirty.extend((A[-1],B[-1]))
    print("Width15 seven weighted dirty labels, unique clean Gauss row: literal early/late guards")
    print("p211: 5 endpoint weights and 10/10 full graph/strict cross pairs:",
          tuple(prod_nonzero(L,n) for L,n in ((radau,5),(graph,20),(dirty,20))))

def seven_weighted_dirty_central_one_split():
    from itertools import combinations, product
    from sympy import GF
    from sympy.polys.rings import ring

    place(10079,(613,2326,5040,7754,9467))
    R,v,u=ring("v,u",GF(p))
    U,_=ring("u",GF(p))
    V,_=ring("v",GF(p))
    # Scalar polynomials in the physical normalized X, with coefficients in R.
    def hull(factors):
        out=[R.one]
        for a,b in factors:
            out=[a*x+b*y for x,y in zip(out+[R.zero],[R.zero]+out)]
        return out
    def integral(F,t,k=0):
        return sum((c*pow(t,i+k+1,p)*inv(i+k+1)
                    for i,c in enumerate(F)),R.zero)
    def model(F,t):
        return integral(F,t)-ev(F,t)
    def head(z,ap,t,reflect=None):
        xs=[R.one,1+z,1+2*z if ap else 3-z]
        T=hull([(-x,R.one) for x in xs])
        F,W=model(T,t),model([R.zero]+T,t)
        coord=0 if z==v else 1
        bank=V if coord==0 else U
        read=lambda A:bank.from_dict({(e[coord],):c for e,c in A.items()})
        assert F.degree(coord)==W.degree(coord)==2 and read(F).gcd(read(W)).degree()==0
        marks=[(x,R.one) for x in xs]+[(W,F)]
        if reflect is not None:
            marks=[(reflect*d-n,d) for n,d in marks]
        return marks
    def leading(A,coord,d,bank):
        return bank.from_dict({(e[1-coord],):c for e,c in A.items() if e[coord]==d})
    def gcds(bank,L):
        g=bank.zero
        for f in L:
            g=g.gcd(f)
        return g
    d=(0,1,1,2)
    roles=[0]*4
    for a in nodes:
        L=[1]
        for t in nodes:
            if t!=a:
                L=mul(L,[q(-t),1])
        w=q(sum(c*inv(j+1) for j,c in enumerate(L))*inv(ev(L,a)))
        length=q(2*inv(w))
        t=q(a*length)
        assert length!=2
        for ap,bp in product((False,True),repeat=2):
            A,B=head(u,ap,t),head(v,bp,q(length-t),length)
            for i,j in product(range(4),repeat=2):
                if i==j==0:
                    continue
                n,e=A[i]
                m,f=B[j]
                E=n*f-m*e
                H=hull([(-n0,d0) for k,(n0,d0) in enumerate(A) if k!=i]
                       +[(-n0,d0) for n0,d0 in B])
                polys=[E]+[integral(H,length,k)-2*ev(H,t)*pow(t,k,p) for k in (0,1)]
                caps=[(d[i],d[j])]+[(4-d[i],4)]*2
                assert E and all(F.degree(0)>0 for F in polys[1:])
                assert all(F.degree(1)<=m and F.degree(0)<=n
                           for F,(m,n) in zip(polys,caps))
                # Eliminate v only in the finite residue chart. At least one
                # polynomial has positive v-degree in each pair.
                assert gcds(U,[U.from_dict(dict(F.resultant(G)))
                               for F,G in combinations(polys,2)]).degree()==0
                # u=infinity, then v=infinity, then both. Use characteristic-
                # zero caps, not the degree actually seen after specialization.
                assert gcds(V,[leading(F,1,m,V)
                               for F,(m,n) in zip(polys,caps)]).degree()==0
                assert gcds(U,[leading(F,0,n,U)
                               for F,(m,n) in zip(polys,caps)]).degree()==0
                assert any(F.get((n,m),0) for F,(m,n) in zip(polys,caps))
                roles[2*(i==3)+(j==3)]+=1
    assert roles==[160,60,60,20]
    print("Width15 seven weighted dirty labels, central sole clean: one split pair excluded")
    print("p10079: all four projective charts cut in each of 300 roles (old/graph:",tuple(roles),")")


def seven_weighted_dirty_paired_head_mismatch(retained=None):
    from itertools import combinations, permutations, product

    place(10079,(613,2326,5040,7754,9467))
    roles=[(I,J) for I in combinations(range(3),2)
           for K in combinations(range(3),2) for J in permutations(K)]
    assert len(roles)==18
    result=[]
    for a in nodes:
        r=[1]
        for b in nodes:
            if b!=a:
                r=mul(r,[q(-b),1])
        g=q(sum(c*inv(i+1) for i,c in enumerate(r))*inv(2*ev(r,a)))
        length=inv(g)
        read=lambda x:q(ev(r,q(g*x)))
        lists=[[],[],[],[]]
        for ap,bp in product((False,True),repeat=2):
            A=(1,1,1 if ap else 3)
            B=(0,1,2 if ap else -1)
            C=(1,1,1 if bp else 3)
            D=(0,1,2 if bp else -1)
            for I,J in roles:
                i,k=I
                j,l=J
                a0,b0,c0=B[i],D[j],q(length-A[i]-C[j])
                a1,b1,c1=B[k],D[l],q(length-A[k]-C[l])
                d=a0*b1-a1*b0
                if not d:
                    # No unknown was reduced: this is the fixed augmented
                    # inconsistency, including a possible zero coefficient row.
                    checks=(a0*c1-a1*c0,b0*c1-b1*c0,
                            c0 if a0==b0==0 else 0,c1 if a1==b1==0 else 0)
                    lists[0].append(next(q(z) for z in checks if q(z)))
                    continue
                u=q((b1*c0-b0*c1)*inv(d))
                v=q((a0*c1-a1*c0)*inv(d))
                x=[q(e+f*u) for e,f in zip(A,B)]
                y=[q(e+f*v) for e,f in zip(C,D)]
                for m,n in zip(I,J):
                    assert q(x[m]+y[n])==length
                _,_,G0,U0,m0,_,_,h0,d0=three_frame([q(g*t) for t in x],ap)
                _,_,G1,U1,m1,_,_,h1,d1=three_frame([q(g*t) for t in y],bp)
                s0,s1=q(G0[i]*G1[j]),q(G0[k]*G1[l])
                r0,r1=read(x[i]),read(x[k])
                e=next(m for m in range(3) if m not in I)
                f=next(m for m in range(3) if m not in J)
                if ap and bp and i+j==k+l==2:
                    # The matched AP heads are identical over characteristic
                    # zero: the unique solution is u=v=(length-2)/2.
                    assert u==v==q((length-2)*half) and e+f==2 and q(x[e]+y[f])==length
                    cuts=(s1*r0-s0*r1,G0[e]*G1[f]*r0-s0*read(x[e]))
                    lists[1].append(next(q(z) for z in cuts if q(z)))
                    continue
                assert len(set(x)&{q(length-t) for t in y})==2
                first=q(s1*r0-s0*r1)
                if first:
                    lists[2].append(first)
                    continue
                if retained is not None:
                    retained.append((a,ap,bp,I,J))
                w0,w1=q(length-y[f]),q(length-x[e])
                B0=h0(w0)-1-U0[1]-U0[2]*d0(w0)
                B1=h1(w1)-1-U1[1]-U1[2]*d1(w1)
                cuts=(ev(m0,w0)*G1[f]*r0-B0*s0*read(w0),
                      ev(m1,w1)*G0[e]*r0-B1*s0*read(x[e]))
                lists[3].append(next(q(z) for z in cuts if q(z)))
        sizes=(19,3,40,10) if a==half else (19,3,50,0)
        result.append(tuple(prod_nonzero(L,n) for L,n in zip(lists,sizes)))
    print("Width15 seven weighted dirty pairs: the actual first-four clock sets differ")
    print("p10079: 95 incompatible spacings, 15 full old matches, 240 old products, 10 fourth products")
    print("Exact nonzero products by clean Gauss node:",result)


def seven_weighted_dirty_center_disjoint_stars():
    from sympy import Matrix, Poly, QQ, Rational, cancel, fraction, resultant, symbols

    y,t,w=symbols("y t w")
    g=Rational(32,225)
    E,A=1-2*g,2-8*g
    r=y**4-Rational(10,9)*y*y+Rational(5,21)
    m0=Rational(1,3)-E*E*(1-2*g)
    m2=Rational(1,5)-E*E/3
    m4=Rational(1,7)-E*E/5
    pencil=Matrix([[-w*m0,m2,-w*m2],[m2,-w*m2,m4],[-w*m2,m4,-w*m4]])
    assert cancel(pencil.det()+w*(m0*m4-m2*m2)*(w*w*m2-m4))==0
    assert A and m2 and m4 and m0*m4-m2*m2
    C=A*A-Rational(10,9)
    discr=4*C*C-4*(1-m4/(m2*A*A))*(C*C-Rational(20,21))
    assert discr<0
    P=lambda a:Poly(a,t,domain=QQ)
    T=P((t*t-Rational(5,21))*m2+m4*(2*t-C)).monic()
    K=(t-1+8*g)/(4*g*g)-2
    L=y*y+A*y+t
    R=Poly(r,y,domain="QQ[t]").rem(Poly(L,y,domain="QQ[t]"))
    r0,r1=R.nth(0),R.nth(1)
    p1=r.subs(y,-E)
    Odd=r0-K*K*p1-K*r1*E
    D=K*p1-r0+r1*(t+E*E)/A
    assert T.degree()==2 and T.gcd(P(K*Odd*D)).degree()==0
    def mod(F):
        n,d=map(P,fraction(cancel(F)))
        return (n*d.invert(T)).rem(T).as_expr()
    rho=mod((K*K-K)/D)
    S2=mod(-rho*r1/(A*K))
    S0=mod(K+rho*r0/K+t*S2)
    m=lambda x:6-18*x+9*x*x-x**3
    B=lambda x:K*(x-5)+4*(x-1)
    def cut(Y,old_defect):
        x=(1+Y)/(2*g)
        return B(x)*rho*r.subs(y,Y)-K*m(x)*old_defect
    def unit(F):
        n,d=map(P,fraction(cancel(F)))
        assert T.gcd(n*d).degree()==0
    for sign in (-1,1):
        unit(cut(sign*E,1))
        n,d=fraction(cancel(cut(sign*y,K)))
        assert not d.has(y)
        unit(d)
        unit(resultant(L,n,y))
    k=K*m(1/(2*g))
    b=B(1/(2*g))
    unit(k*k-S0*b*k+rho*r.subs(y,0)*b*b)
    print("Centered sole clean, disjoint literal STAR triples: no actual fourth clock")
    print("Exact signed three-moment pencil, forced scale one, two old pairs and midpoint cuts")


def seven_weighted_dirty_center_two_shared(frames):
    from sympy import Matrix, Poly, QQ, Rational, Symbol, interpolate

    x=Symbol("x")
    g=Rational(32,225)
    l=1/g
    r=lambda y:252*(g*y)**4-504*(g*y)**3+308*(g*y)**2-56*(g*y)+2
    P=lambda a:Poly(a,x,domain=QQ)
    def head(u,ap):
        U=-2+4*x-x*x
        if ap:
            U+=2*(3*u-2)*(x-1)*(x-1-u)/(-2+u+4*u*u-u**3)
        U=P(U).as_expr()
        X=[1,1+u,1+2*u if ap else 3-u]
        return X,U,[U.subs(x,t) for t in X]
    def moment(P):
        return sum(c*g**(-i)/(i+1) for (i,),c in P.terms())-2*g*P.eval(l/2)
    old=set()
    for a,ap,bp,I,J in frames:
        assert a==half
        A=(1,1,1 if ap else 3)
        B=(0,1,2 if ap else -1)
        C=(1,1,1 if bp else 3)
        D=(0,1,2 if bp else -1)
        i,k=I
        j,h=J
        d=B[i]*D[h]-B[k]*D[j]
        a0,a1=l-A[i]-C[j],l-A[k]-C[h]
        u,v=(a0*D[h]-a1*D[j])/d,(B[i]*a1-B[k]*a0)/d
        old.add((ap,bp,u,v))
    assert len(old)==10
    for ap,bp,u,v in old:
        A,U,G=head(u,ap)
        B,_,H=head(v,bp)
        B=[l-t for t in B]
        C=set(A)&set(B)
        assert len(C)==2
        x0,x1=sorted(C)
        rho=G[A.index(x0)]*H[B.index(x0)]/r(x0)
        assert rho*r(x1)==G[A.index(x1)]*H[B.index(x1)]
        X=sorted(set(A)|set(B))
        D=P((x-X[0])*(x-X[1])*(x-X[2])*(x-X[3]))
        m=[moment(D*P(x**j)) for j in range(6)]
        A0=Matrix([m[i:i+3] for i in range(3)])
        assert A0.det()
        Q3=P(x**3+sum(v*x**i for i,v in enumerate(-A0.inv()*Matrix(m[3:]))))
        F0,F1=[],[]
        for z in X:
            if z in A:
                b=G[A.index(z)]
                F0.append(b)
                F1.append(rho*r(z)/b)
            else:
                b=H[B.index(z)]
                F0.append(rho*r(z)/b)
                F1.append(b)
        S0,S1=[P(interpolate(list(zip(X,F)),x)) for F in (F0,F1)]
        assert S1.nth(3)
        tau=-S0.nth(3)/S1.nth(3)
        assert tau
        S=(S0+tau*S1).as_expr()
        rho*=tau
        k=1+2*u-u*u
        h=1+(x-1)/k
        d=Rational(2,3)*(x+h)
        B0=h-1-U.coeff(x,1)/2-U.coeff(x,2)*d/2
        m=P(U).integrate().as_expr()-U
        for z in set(X)-C:
            b=G[A.index(z)] if z in A else tau*H[B.index(z)]
            assert B0.subs(x,z)*rho*r(z)-m.subs(x,z)*b
        assert Q3.gcd(P(m*m-S*B0*m+rho*r(x)*B0**2)).degree()==0
    print("Two old matches: ten centered rational missing cubics and fourth cuts")


def seven_weighted_dirty_center_symmetric_ap():
    from sympy import Matrix, Poly, QQ, Rational, cancel, fraction, symbols
    u,x=symbols("u x")
    g=Rational(32,225)
    E=1-2*g
    d=2*g
    A=2*E-3*d*u
    t=E*E-3*E*d*u+2*d*d*u*u
    m2=Rational(1,5)-E*E/3
    m4=Rational(1,7)-E*E/5
    P=lambda a:Poly(a,u,domain=QQ)
    T=P((t*t-Rational(5,21))*m2+m4*(2*t-A*A+Rational(10,9))).monic()
    assert T.degree()==4 and T.gcd(T.diff()).degree()==0
    def unit(q):
        n,s=map(P,fraction(cancel(q)))
        assert T.gcd(n*s).degree()==0
    def red(q):
        n,s=map(P,fraction(cancel(q)))
        return (n*s.invert(T)).rem(T).as_expr()
    k=1+2*u-u*u
    H=-2+u+4*u*u-u**3
    D=4*u**3-12*u*u+3*u+2
    unit(k*H*D)
    G=[1,red(k),red(-k*D/H)]
    Y=[-E,d*u-E,2*d*u-E]
    r=lambda y:y**4-Rational(10,9)*y*y+Rational(5,21)
    unit(Matrix([[r(y),b*y,b*b] for y,b in zip(Y,G)]).det())
    S=Matrix([[b,b*y*y,-r(y)] for y,b in zip(Y,G)])
    delta=red(S.det())
    unit(delta)
    values=[]
    for j in range(3):
        M=S.copy()
        M[:,j]=Matrix([b*b for b in G])
        values.append(red(red(M.det())/delta))
    s0,s2,rho=values
    U=-2+4*x-x*x+red(2*(3*u-2)/H)*(x-1)*(x-1-u)
    U=Poly(U,x).as_expr()
    h=1+(x-1)*red(1/k)
    B=h-1-U.coeff(x,1)/2-U.coeff(x,2)*(x+h)/3
    m=Poly(U,x).integrate().as_expr()-U
    for y,b in zip(Y,G):
        for e in (-1,1):
            z=(1+e*y)/d
            unit(B.subs(x,z)*rho*r(y)-m.subs(x,z)*b)
    a,c=m.subs(x,1/d),B.subs(x,1/d)
    unit(a*a-s0*c*a+rho*r(0)*c*c)
    return T


def seven_weighted_dirty_sole_clean_close():
    from itertools import combinations, product
    from math import comb
    from sympy import GF
    from sympy.polys.rings import ring

    matched=[]
    seven_weighted_dirty_paired_head_mismatch(matched)
    seven_weighted_dirty_center_two_shared(matched)
    T0=seven_weighted_dirty_center_symmetric_ap()
    seven_weighted_dirty_center_disjoint_stars()

    place(10079,(613,2326,5040,7754,9467))
    R,v,u=ring("v,u",GF(p))
    U,_=ring("u",GF(p))
    def ru(F):
        assert F.degree(0)<=0
        return U.from_dict({(j,):c for (i,j),c in F.items()})
    def lift(F):
        return R.from_dict({(0,j):c for (j,),c in F.items()})
    T=U.from_dict({m:q(int(c.numerator)*inv(int(c.denominator))) for m,c in T0.terms()})
    assert T.degree()==4 and T.gcd(T.diff(0)).degree()==0
    def hull(A):
        Q=[1]
        for a in A:Q=mul(Q,[q(-a),1])
        return Q
    def muls(A):
        Z=R.one
        for z in A:Z*=z
        return Z
    def reflect(F,l):
        return [sum(comb(j,i)*F[j]*l**(j-i)*(-1)**i
                    for j in range(i,len(F))) for i in range(len(F))]
    def det(A):
        a,b,c=A
        return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
                +a[2]*(b[0]*c[1]-b[1]*c[0]))
    def cof(A):
        return [(-1)**j*det([r[:j]+r[j+1:] for r in A]) for j in range(4)]
    def model(u,ap,r):
        k=1+2*u-u*u
        if not ap:
            a=(R.one,1+u,3-u)
            F=list(map(R,r))
            W=R.zero
            for i in range(4,1,-1):
                c=F[i]
                W+=c
                F[i-1]+=4*c
                F[i-2]-=(k+2)*c
            c=ev(r,1)+W
            return a,[-2,4,-1],R.one,[F[0]+(k+2)*c,F[1]-4*c,c],k,[R.one,k,k]
        H=-2+u+4*u*u-u**3
        D=4*u**3-12*u*u+3*u+2
        U=[-2*H+2*(3*u-2)*(1+u),4*H-2*(3*u-2)*(2+u),-H+2*(3*u-2)]
        a=(R.one,1+u,1+2*u)
        B=[k*D*ev(r,a[0]),-2*D*ev(r,a[1]),-H*ev(r,a[2])]
        W=[R.zero]*3
        for i in range(3):
            j,m=[j for j in range(3) if j!=i]
            W=[z+B[i]*c for z,c in zip(W,[a[j]*a[m],-a[j]-a[m],R.one])]
        return a,U,H,[z.exquo(u*u) for z in W],2*k*D,[H,k*H,-k*D]
    def res(A,B,pad=None):
        assert A.degree(0)==4 or pad is None
        C=U.from_dict(dict(A.resultant(B)))
        if pad is not None:
            C*=U.from_dict({(j,):c for (i,j),c in A.items() if i==4})**(pad-B.degree(0))
        return C

    weights={a:q(sum(c*inv(i+1) for i,c in enumerate(f))*inv(ev(f,a)))
             for a in nodes for f in [hull([b for b in nodes if b!=a])]}
    one,zero={},[]
    for a in nodes:
        l=q(2*inv(weights[a]))
        mesh=[(q(l*b),weights[b]) for b in nodes if b!=a]
        r=hull([x for x,b in mesh])
        rr=reflect(r,l)
        for ap,bp in product((False,True),repeat=2):
            c=(1,1,1 if ap else 3)
            d=(0,1,2 if ap else -1)
            e=(1,1,1 if bp else 3)
            f=(0,1,2 if bp else -1)
            for i,j in product(range(3),repeat=2):
                if i==j==0:
                    continue
                if j:
                    x,y=u,(l-c[i]-e[j]-d[i]*u)*inv(f[j])
                else:
                    x,y=R(q((l-c[i]-e[j])*inv(d[i]))),u
                A,UF,HF,VF,DF,GF0=model(x,ap,r)
                B,UR,HR,VR,DR,GR0=model(y,bp,rr)
                B=[l-y for y in B]
                X=list(A)+[x for k,x in enumerate(B) if k!=j]
                assert A[i]==B[j]
                ms=[sum((b*x**k*muls(x-t for t in X) for x,b in mesh),R.zero)
                    for k in range(5)]
                Q=ru(det([ms[k:k+3] for k in range(3)]))
                deg=6 if i==0 or j==0 else 9
                if a==half and ((i==0 and j==2 and bp) or (j==0 and i==2 and ap)):
                    deg=4+int(ap if i==0 else bp)
                assert Q.degree()==deg
                UR,VR=reflect(UR,l),reflect(VR,l)
                r0=ev(r,A[i])
                p0=GF0[i]*GR0[j]
                P0=[r0*HR*DR*c-p0*d for c,d in zip(UF,VR)]
                P1=[r0*HF*DF*c-p0*d for c,d in zip(UR,VF)]
                V=Q
                for i1,j1 in combinations(range(3),2):
                    V=V.gcd(ru(P0[i1]*P1[j1]-P0[j1]*P1[i1]))
                assert V.degree()==0
                one[deg]=one.get(deg,0)+1

        for ap,bp in ((False,False),(False,True),(True,True)):
            if not ap and not bp and a==half:
                continue  # exact rational STAR helper
            A,UF,HF,VF,DF,_=model(u,ap,r)
            B,UR,HR,VR,DR,_=model(v,bp,rr)
            X=list(A)+[l-x for x in B]
            m=[sum((b*x**k*muls(x-t for t in X) for x,b in mesh),R.zero)
               for k in range(4)]
            F=[m[0]*m[2]-m[1]*m[1],m[0]*m[3]-m[1]*m[2],m[1]*m[3]-m[2]*m[2]]
            assert all(z.degree(0)==z.degree(1)==4 for z in F)
            UR,VR=reflect(UR,l),reflect(VR,l)
            C=cof([list(row) for row in zip(UF,VF,[-v for v in UR],[-v for v in VR])])
            E=HF*DF*C[0]*C[1]-HR*DR*C[2]*C[3]
            assert 0<=E.degree(0)<=18 and E.degree(1)<=18
            pair=[res(g,h) for g,h in combinations(F,2)]
            assert all(g.degree()==32 for g in pair)
            if a==half and ap and bp:
                # The exact characteristic-zero T factor is proved
                # by the symmetric dirty hull and the simple T roots.
                pair=[g.exquo(T) for g in pair]
                V=[((g-g.compose({v:u})).exquo(v-u)).rem(lift(T)) for g in F]
                assert all(g.degree(0)==3 for g in V)
                assert all(res(g,h).gcd(T).degree()==0 for g,h in combinations(V,2))
            Q=U.zero
            for g in pair+[res(g,E,18) for g in F]:
                Q=Q.gcd(g)
            assert Q.degree()==0
            zero.append(int(pair[0].LC))
    assert one=={4:2,5:2,6:76,9:80} and len(zero)==14
    print("Width15 seven weighted dirty labels: the sole-clean census is excluded")
    print("p10079: one-old exact degree counts",sorted(one.items()),
          "; 14 disjoint padded roles, pure leading product",prod_nonzero(zero,14))
    print("Centered AP/AP diagonal quartic: exact physical scale and seventh-label cuts")


def _ap_fresh_exact_old_resultant(E, F, K, U):
    # Degree-five padded Bezout determinant over the exact Gauss field.
    # Integer arrays use powers of 63 times its generator and of u.
    from math import lcm
    n, size, scale_t = 5, 206, 63
    m = [Fraction(c.numerator, c.denominator) for c in reversed(K.mod.to_list())]
    d = len(m)-1
    m = [c*scale_t**(d-i)/m[d] for i,c in enumerate(m)]
    assert d==8 and m[-1]==1 and all(c.denominator==1 for c in m)
    m = list(map(int,m))

    def coeffs(P):
        C={(i,j,k):Fraction(a.numerator,a.denominator*scale_t**k)
           for (i,j),c in P.items() for k,a in enumerate(reversed(c.to_list()))}
        den=lcm(*(a.denominator for a in C.values()))
        A=[[0]*(size*d) for _ in range(n+1)]
        for (i,j,k),a in C.items():
            A[i][j*d+k]=int(den*a)
        return A

    stride=2*d-1
    span=size*stride
    zero=[0]*(size*d)
    one=[1]+zero[1:]

    def times(A,B):
        a,b=max(map(abs,A)),max(map(abs,B))
        if not a or not b:
            return zero
        # Balanced signed tiles: the unreduced convolution has at most
        # size*d terms per tile; no tile can carry into its neighbour.
        width=(a.bit_length()+b.bit_length()+(size*d).bit_length()+8)//8
        bits=8*width
        mask=(1<<(bits*span))-1
        bias=(mask//((1<<bits)-1))<<(bits-1)
        offset=1<<(bits-1)
        pad=offset.to_bytes(width,"little")*(stride-d)

        def pack(C):
            raw=b"".join(b"".join((C[i*d+j]+offset).to_bytes(width,"little")
                                  for j in range(d))+pad for i in range(size))
            return int.from_bytes(raw,"little")-bias

        raw=((pack(A)*pack(B)+bias)&mask).to_bytes(span*width,"little")
        S=[]
        for i in range(size):
            start=i*stride*width
            L=[int.from_bytes(raw[start+j*width:start+(j+1)*width],"little")-offset
               for j in range(stride)]
            for j in range(stride-1,d-1,-1):
                if L[j]:
                    for k in range(d):
                        L[j-d+k]-=L[j]*m[k]
            S.extend(L[:d])
        return S

    plus=lambda A,B:[a+b for a,b in zip(A,B)]
    neg=lambda A:[-a for a in A]
    E,F=coeffs(E),coeffs(F)
    A=[[zero]*n for _ in range(n)]
    for i in range(1,n+1):
        for j in range(i):
            c=plus(times(E[i],F[j]),neg(times(E[j],F[i])))
            for k in range(i-j):
                A[i-1-k][j+k]=plus(A[i-1-k][j+k],c)
    D={0:one}
    for i in range(n):
        nextD={}
        for used,a in D.items():
            for j in range(n):
                bit=1<<j
                if used&bit:
                    continue
                col=used|bit
                term=times(a,A[i][j])
                if (used>>j).bit_count()%2:
                    term=neg(term)
                nextD[col]=plus(nextD.get(col,zero),term)
        D=nextD
    a=63*K.unit
    C={}
    out=D[(1<<n)-1]
    for i in range(size):
        v=K.zero
        for z in reversed(out[i*d:(i+1)*d]):
            v=a*v+z
        if v:
            C[i,]=v
    return U.from_dict(C)


def ap_three_early_dirty_fresh_gaussian_fifth_regular():
    from math import prod
    from sympy import GF, QQ, sqrt
    from sympy.polys.rings import ring
    global q,inv
    qr,ir=q,inv
    counts=[0]*5
    nonzero=[1]*7

    def frames(K,gs,data,exact):
        global q,inv
        A,av=ring("v",K)
        U,u=ring("u",K)
        R,v,z_u=ring("v,u",K)
        q=lambda a:A(a)
        def inv(a):
            f=A(a)
            assert f and f.degree(av)==0
            return A(K.one/f.LC)

        def box(P):
            return R.from_dict({(j,i):c for i,f in enumerate(P) for (j,),c in A(f).items()})

        def only(P):
            assert P.degree(v)<=0
            return U.from_dict({(j,):c for (i,j),c in P.items()})

        def res(P,Q):
            return U.from_dict(dict(P.resultant(Q)))

        def dg(P,*Q):
            for a in Q:
                P=P.gcd(a)
            return P.degree(u)

        def record(j,a):
            assert a
            nonzero[j]=(nonzero[j]*int(a))%p

        H,k,D,W,eps,Un,T,m,B,*_=data
        y,z=1+z_u,1+2*z_u
        Uy,Uz=box(u_eval(Un,[1,1])),box(u_eval(Un,[1,2]))
        bv,mv=box(u_eval(B,[av])),box(u_eval(m,[av]))
        scale_h=box(scale(mul(k,H),3))
        b0,b1=map(box,B)
        bn=lambda x:b0+b1*x
        basic=[u,u-1,u-2,only(box(k)),only(box(H)),only(box(D))]
        old_roots=[4*u*u+u-2,u**5-9*u**4+14*u**3+16*u*u-6*u-4,2*u**3-8*u*u+u+2]
        for r,g,b in zip(([1],[1,1],[1,2]),old_roots,
                         [basic[3]*(u-2),u-1,-basic[4]]):
            assert only(box(u_eval(B,r)))==b*g
        m_v=[U.from_dict({(j,):c for (i,j),c in mv.items() if i==h}) for h in range(4)]

        for i,w in enumerate(gs):
            if i==0:
                continue
            aw=A(w)
            for j,s in enumerate(gs):
                ass=A(s)
                phi=lambda f:u_eval(u_mu(f),[ass])
                c0=phi(m)
                vp,vq=phi(Un),phi([[]]+Un)
                tc=phi(T)
                rr=sub(vq,scale(vp,av))
                cc=scale(mul(mul(k,H),c0),3)
                assert cc==add(add(mul(B[0],vp),mul(B[1],vq)),mul(eps,tc))
                er,fr,den,rr0=ap_early_univariate(data,av,aw,phi)
                assert rr0==rr
                ell=lambda x:bn(x)*box(rr)-box(cc)*(x-v)
                assert ell(w)==-box(den)
                E,F=(box(f).exquo(w-v) for f in (er,fr))
                assert (E.degree(v),F.degree(v),E.degree(z_u),F.degree(z_u))==(5,5,22,19)
                C0,VP,VQ,GT=map(only,map(box,(c0,vp,vq,tc)))
                assert C0.degree(u)==3 and GT.degree(u)==2
                GR=sum((c*VQ**h*VP**(3-h) for h,c in enumerate(m_v)),U.zero)
                assert GR.degree(u)==12
                if j==0:
                    GR=GR.exquo(u-2)
                old_paid=[(a,e) for a,e in zip(basic,(33,15,9 if j==0 else 8,6,1,5))]
                old_paid.append((C0,6 if i==j else 5))
                ghosts=old_roots+[GR,GT]
                factors=old_paid+[(a,1) for a in ghosts]
                L=_ap_fresh_exact_old_resultant(E,F,K,U) if exact else res(E,F)
                assert L.degree(u)==195
                for f,e in factors:
                    L=L.exquo(f.monic()**e)
                assert L.degree(u)==(67 if i==j else 70)
                counts[0 if exact else 1]+=1

                if not exact:
                    simple=prod(old_roots)*GR
                    assert dg(simple,simple.diff(u))==dg(simple,GT)==0
                    assert dg(simple*GT,prod(a for a,e in old_paid))==0
                    assert all(dg(a,w-b)==0 for a,b in zip(old_roots,(U.one,1+u,1+2*u)))
                    assert dg(GR,VP)==dg(GR,w*VP-VQ)==0
                    assert dg(GT,only(b1))==dg(GT,only(bn(w)))==0
                    record(0,L.LC)

                P=u_sub(u_scale(u_mul([[-av],[1]],Un),c0),u_scale(m,rr))
                assert not phi(P)
                A0=u_mu(u_mu(P))
                B0=u_mu(u_sub([[]]+P,u_scale(P,[ass])))
                aa,bb=u_eval(A0,[ass]),u_eval(B0,[ass])
                for h,t in enumerate(gs):
                    if h==j:
                        continue
                    Z=box(sub(mul(aa,u_eval(B0,[A(t)])),mul(u_eval(A0,[A(t)]),bb)))
                    assert (Z.degree(v),Z.degree(z_u))==(2,12)
                    if not exact:
                        re,rf=res(E,Z),res(F,Z)
                        assert dg(L,re,rf)==0
                        record(1,re.LC)
                        record(2,rf.LC)
                        counts[2]+=1

                for h,a in enumerate(gs):
                    if h==i:
                        continue
                    other=[b for b in gs if b not in (gs[0],w,a)]
                    p0=lambda x:prod(x-b for b in other)
                    if h==0:
                        Q=(z-y)*Uy*Uz*p0(v)*bv-scale_h*mv*((z-v)*Uz*p0(y)+(v-y)*Uy*p0(z))
                        Q=Q.exquo((v-y)*(v-z))
                        Z=ell(1)
                        assert Q.degree(v)==2 and Z.degree(v)==1
                        if not exact:
                            re,rf,rh=res(E,Z),res(F,Z),res(Q,Z)
                            assert dg(L,re,rf,rh)==0
                            record(3,re.LC)
                            record(4,rh.LC)
                            counts[3]+=1
                    else:
                        Z=(z-y)*Uy*Uz*p0(v)*bv*bv*box(rr)
                        Z-=scale_h*mv*((z-v)*Uz*p0(y)*ell(y)+(v-y)*Uy*p0(z)*ell(z))
                        Z=Z.exquo((v-y)*(v-z))
                        assert Z.degree(v)==3
                        if not exact:
                            re,rf=res(E,Z),res(F,Z)
                            assert dg(L,re,rf)==0
                            record(5,re.LC)
                            record(6,rf.LC)
                            counts[4]+=1

    try:
        q=lambda a:a
        inv=lambda a:Fraction(1,a)
        data=ap_early_u_frame(True)
        ta=sqrt((35+2*sqrt(70))/63)
        tb=sqrt((35-2*sqrt(70))/63)
        K=QQ.algebraic_field(ta,tb)
        ta,tb=K.convert(ta),K.convert(tb)
        frames(K,tuple((K.one+a)/(K.one+ta) for a in (ta,-ta,tb,-tb,K.zero)),data,True)
        q,inv=qr,ir
        place(1000033,(264181,457184,500017,542850,735853))
        a,b=nodes[:2]
        gs=tuple(q(x*inv(a)) for x in (a,q(1-a),b,q(1-b),half))
        frames(GF(p),gs,ap_early_u_frame(),False)
    finally:
        q,inv=qr,ir
    assert counts==[20,20,80,20,60]
    print("Width15 three early distinct outsiders, AP dirty fresh Gaussian fifth, regular clean graph")
    print("Exact/finite old graphs, no-live/same-live/fresh-live:",tuple(counts))
    print("p1000033 retained degrees 67/70 and nonzero leading products:",tuple(nonzero))


if "--three-distinct-outsiders-three-early-ap-regular-repeated-gauss-fourth" in argv[1:]:
    ap_three_early_repeated_gaussian_fourth()
elif "--three-distinct-outsiders-three-early-ap-clean-complement-gauss-fourth" in argv[1:]:
    ap_three_early_fresh_fourth_clean_complement()
elif "--three-distinct-outsiders-three-early-ap-clean-third-gauss-fourth" in argv[1:]:
    ap_three_early_clean_third_gauss_fourth()
elif "--three-distinct-outsiders-three-early-ap-regular-gauss-fourth" in argv[1:]:
    ap_three_early_fixed_fourth_regular()
elif "--three-distinct-outsiders-three-early-nonzero-kappa-ap-lost-degree" in argv[1:]:
    ap_three_distinct_lost_degree()
elif "--three-distinct-outsiders-three-early-nonzero-kappa-mixed-ap" in argv[1:]:
    ap_three_distinct_three_early_mixed()
elif "--regular-mixed-star-paid-model-sign-corrected" in argv[1:]:
    print("Corrected actual scalar model F=-R*T+ell*(g-U): p=-R*T-ell*U")
    three_distinct_three_early_mixed_star_regular()
elif "--ap-paid-model-sign-corrected" in argv[1:]:
    print("Corrected actual scalar model F=-R*T+ell*(g-U): p=-R*T-ell*U")
    ap_both_late_regular()
    ap_three_distinct_two_early_both_late()
elif "--double-single-outsider-zero-kappa-live-alpha" in argv[1:]:
    double_single_zero_kappa_live_alpha()
elif "--double-single-outsider-clean-fourth-beta" in argv[1:]:
    double_single_clean_fourth_beta()
elif "--double-single-outsider-both-late-clean-fifth" in argv[1:]:
    double_single_outsider_both_late_clean_fifth()
elif "--double-single-outsider-active-alpha-13-14" in argv[1:]:
    double_single_active_alpha_terminal_triple()
elif "--double-single-outsider-both-late-all-dirty" in argv[1:]:
    double_single_outsider_both_late_all_dirty()
elif "--double-single-outsider-gaussian-endpoints" in argv[1:]:
    double_single_gaussian_endpoints()
elif "--double-single-outsider-dead-fourth" in argv[1:]:
    double_single_outsider_dead_fourth()
elif "--double-single-outsider-early-census" in argv[1:]:
    double_single_outsider_early_census()
elif "--many-same-outsiders" in argv[1:]:
    many_same_outsiders()
elif "--three-same-outsiders" in argv[1:]:
    three_same_outsiders()
elif "--ap-both-early-regular-repeats" in argv[1:]:
    ap_both_early_regular_repeats()
elif "--double-single-outsider-both-early-ap-repeat" in argv[1:]:
    double_single_both_early_ap_repeat()
elif "--ap-both-early-lost-degree" in argv[1:]:
    ap_both_early_lost_degree()
elif "--ap-both-early-drop-guards" in argv[1:]:
    ap_both_early_drop_guards()
elif "--double-single-outsider-zero-kappa-repeat-fifth" in argv[1:]:
    double_single_zero_kappa_repeat_fifth()
elif "--double-single-outsider-dead-nonbinary-star-nonzero-kh" in argv[1:]:
    double_single_dead_nonbinary_star_nonzero_kh()
elif "--double-single-outsider-dead-binary-nonzero-kh-one-dirty" in argv[1:]:
    double_single_dead_binary_nonzero_kh_one_dirty()
elif "--double-single-outsider-dead-binary-nonzero-kh-two-dirty" in argv[1:]:
    double_single_dead_binary_nonzero_kh_two_dirty()
elif "--double-single-outsider-dead-binary-ap-zero-kh" in argv[1:]:
    double_single_dead_binary_zero_kh()
elif "--double-single-outsider-dead-binary-star-zero-kh" in argv[1:]:
    double_single_dead_binary_zero_kh(ap=False)
elif "--zero-kappa-ap-binary" in argv[1:]:
    zero_kappa_ap_binary()
elif "--zero-kappa-ap-nonbinary" in argv[1:]:
    zero_kappa_ap_nonbinary()
elif "--ap-both-early-regular-fresh" in argv[1:]:
    ap_both_early_regular_fresh()
elif "--zero-kappa-star-binary-one-dirty" in argv[1:]:
    zero_kappa_star_binary_one_dirty()
elif "--three-distinct-outsiders-three-early-zero-kappa-nonbinary" in argv[1:]:
    three_distinct_three_early_zero_kappa_nonbinary_ap()
elif "--three-distinct-outsiders-three-early-nonzero-kappa-both-initial-star" in argv[1:]:
    three_distinct_three_early_both_initial_star()
elif "--three-distinct-outsiders-three-early-nonzero-kappa-clean-fourth-mixed-star" in argv[1:]:
    three_distinct_three_early_mixed_star_clean_fourth()
elif "--three-distinct-outsiders-three-early-nonzero-kappa-regular-mixed-star" in argv[1:]:
    three_distinct_three_early_mixed_star_regular(historical=True)
elif "--three-distinct-outsiders-three-early-zero-kappa-binary-one-dirty-two-visible" in argv[1:]:
    three_distinct_three_early_binary_one_dirty_two_visible()
elif "--three-distinct-outsiders-three-early-zero-kappa-binary-one-dirty-visible-high" in argv[1:]:
    three_distinct_three_early_binary_one_dirty_visible_high()
elif "--three-distinct-outsiders-three-early-zero-kappa-binary-one-dirty-visible-low" in argv[1:]:
    three_distinct_three_early_binary_one_dirty_visible_low()
elif "--three-distinct-outsiders-three-early-zero-kappa-binary-one-dirty-invisible" in argv[1:]:
    three_distinct_three_early_binary_two_dirty_high_kj(one_dirty=True)
elif "--three-distinct-outsiders-three-early-zero-kappa-binary-two-dirty" in argv[1:]:
    three_distinct_three_early_binary_two_dirty()
elif "--three-distinct-outsiders-three-early-zero-kappa-binary-many-dirty" in argv[1:]:
    three_distinct_three_early_zero_kappa_binary_many_dirty()
elif "--three-distinct-outsiders-zero-kappa-binary-one-dirty" in argv[1:]:
    three_distinct_binary_one_dirty()
elif "--three-distinct-outsiders-zero-kappa-nonbinary-star" in argv[1:]:
    three_distinct_zero_kappa_nonbinary_star()
elif "--three-distinct-outsiders-two-early" in argv[1:]:
    ap_three_distinct_two_early_both_late(historical=True)
elif "--ap-both-late-clean-clean" in argv[1:]:
    ap_both_late_clean_clean()
elif "--zero-kappa-star-binary-equal-h" in argv[1:]:
    zero_kappa_star_binary_equal_h()
elif "--ap-both-late-clean-fourth-dirty-fifth" in argv[1:]:
    ap_both_late_clean_fourth_dirty_fifth()
elif "--zero-kappa-star-binary-two-dirty" in argv[1:]:
    zero_kappa_star_binary_two_dirty()
elif "--ap-both-late-clean-fifth" in argv[1:]:
    ap_both_late_clean_fifth()
elif "--ap-both-late-regular" in argv[1:]:
    ap_both_late_regular(historical=True)
elif "--ap-mixed-early-outsiders" in argv[1:]:
    ap_mixed_early_outsiders()
elif "--zero-kappa-star-rank-three" in argv[1:]:
    zero_kappa_star_rank_three()
elif "--star-mixed-early-outsiders" in argv[1:]:
    star_mixed_early_outsiders()
elif "--star-two-early-outsiders" in argv[1:]:
    star_two_early_outsiders()
elif "--double-single-outsider-both-early-star-repeat" in argv[1:]:
    double_single_both_early_star_repeat()
elif "--twice-strict-clean-window" in argv[1:]:
    twice_strict_clean_window()
elif "--double-single-outsider-beta-early-alpha-repeat" in argv[1:]:
    double_single_beta_early_alpha_repeat()
elif "--clean-same-outsider" in argv[1:]:
    clean_same_outsider()
elif "--common-reflected-outsider" in argv[1:]:
    common_reflected_outsider()
elif "--unique-outsider" in argv[1:]:
    unique_outsider()
elif "--double-single-outsider-alpha-early-repeat-fifth" in argv[1:]:
    double_single_alpha_early_repeat_fifth()
elif "--late-outsider-guards" in argv[1:]:
    late_outsider_guards()
elif "--early-outsider" in argv[1:]:
    early_outsider()
elif "--five-dirty-pairs-quadratic-clean-bank" in argv[1:]:
    five_dirty_pairs_quadratic_clean_bank()
elif "--five-dirty-pairs-nonquadratic-clean-rank" in argv[1:]:
    five_dirty_pairs_nonquadratic_clean_rank()
elif "--seven-weighted-dirty-one-clean-head" in argv[1:]:
    seven_weighted_dirty_one_clean_head()
elif "--three-distinct-outsiders-three-early-ap-dirty-repeated-gauss-fifth" in argv[1:]:
    ap_three_early_dirty_repeated_gaussian_fifth()
elif "--three-distinct-outsiders-three-early-ap-double-clean-exterior-fourth" in argv[1:]:
    ap_three_early_exterior_fourth_double_clean()
elif "--three-distinct-outsiders-three-early-ap-clean-third-exterior-fourth" in argv[1:]:
    ap_three_early_exterior_clean_third()
elif "--three-distinct-outsiders-three-early-ap-clean-exterior-fourth" in argv[1:]:
    ap_three_early_exterior_clean_fourth()
elif "--seven-weighted-dirty-central-one-split" in argv[1:]:
    seven_weighted_dirty_central_one_split()
elif "--three-distinct-outsiders-three-early-ap-dirty-fresh-gauss-fifth-singular" in argv[1:]:
    ap_three_early_dirty_fresh_gaussian_fifth_singular()
elif "--three-distinct-outsiders-three-early-ap-dirty-fourth-clean-gauss-fifth" in argv[1:]:
    ap_three_early_dirty_fourth_clean_gaussian_fifth()
elif "--seven-weighted-dirty-paired-head-mismatch" in argv[1:]:
    seven_weighted_dirty_paired_head_mismatch()
elif "--seven-weighted-dirty-sole-clean-close" in argv[1:]:
    seven_weighted_dirty_sole_clean_close()
elif "--three-distinct-outsiders-three-early-ap-dirty-fresh-gauss-fifth-regular" in argv[1:]:
    ap_three_early_dirty_fresh_gaussian_fifth_regular()
else:
    five_gauss()
