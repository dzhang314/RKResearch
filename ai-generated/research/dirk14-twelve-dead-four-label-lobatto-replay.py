#!/usr/bin/env python3
# Finite-field certificate for the four-dead-label Lobatto bootstrap.
from itertools import combinations
from math import comb, prod

p=1237
D=[1,-27,225,-825,1485,-1287,429]
roots=[184,435,507,731,803,1054]
assert all(p%d for d in range(2,36))
assert all(j%p for j in range(1,8)) and D[-1]%p
assert [sum(c*comb(i,j)*(-1)**j for i,c in enumerate(D) if i>=j)
        for j in range(len(D))]==D  # D(1-y)=D(y)
def ev(poly,x):
    y=0
    for c in poly[::-1]: y=(x*y+c)%p
    return y
assert len(set(roots+[1]))==7 and all(roots) and all(ev(D,r)==0 for r in roots)
assert ev(D,0)==ev(D,1)==1
def conv(f,g):
    c=[0]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,w in enumerate(g):
            c[i+j]=(c[i+j]+v*w)%p
    return c
X=roots+[1]
expect=[1192,787,994,395]
for k,e in zip(range(2,6),expect):
    vals=[]
    for u in X:
        for prior in combinations([v for v in X if v!=u], k-1):
            f=[0,1]
            for v in prior+(u,):
                f=conv(f,[-v,1])
            vals.append(ev([0]+[v*pow(i+1,-1,p)%p for i,v in enumerate(f)],u))
    assert len(vals)==7*comb(6,k-1) and all(vals)
    assert prod(vals)%p==e
    print("tuple size",k,"nonzero residues",len(vals),"product",e)

# Grade-seven scalar hull at the pinned nonzero-pool four-late cut.
# The prefix above is the original length guard; use the same split place.
from itertools import permutations

def hull(nodes):
    f=[1]
    for x in nodes:
        f=conv(f,[-x,1])
    return f

def inv(x):
    return pow(x % p,-1,p)

def J(f):
    return [0]+[c*inv(j+1)%p for j,c in enumerate(f)]

def card(nodes):
    out={}
    for x in nodes:
        f=hull(y for y in nodes if y!=x)
        q=inv(ev(f,x))
        out[x]=[q*c%p for c in f]
    return out

def det(rows):
    rows=[[v%p for v in row] for row in rows]
    out=1
    for j in range(len(rows)):
        i=next((i for i in range(j,len(rows)) if rows[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            rows[i],rows[j],out=rows[j],rows[i],-out
        row=rows[j]
        out=out*row[j]%p
        z=inv(row[j])
        for i in range(j+1,len(rows)):
            q=rows[i][j]*z%p
            rows[i]=[(a-q*b)%p for a,b in zip(rows[i],row)]
    return out

cc,cp,wg=[0,0],[1,1],[1,1]
qc,qp=[0,0],[1,1]
for h,r in permutations(roots,2):
    S=[x for x in roots if x not in (h,r)]+[1]
    omega={x:ev(J(f),r) for x,f in card([0,r,*S]).items()}
    L=card([0,*S])
    Jtab={x:J(f) for x,f in L.items()}
    JH=J(hull([0,*S]))
    C={x:ev(JH,x) for x in S}
    assert all(omega[x] for x in S) and all(C.values())
    for a,b in combinations(S,2):
        k=int(1 in (a,b))
        fa,fb=inv(omega[a]*(a-b)),inv(omega[b]*(b-a))
        wg[k]=wg[k]*omega[a]*omega[b]%p
        Jf=J([(fa*u+fb*v)%p for u,v in zip(L[a],L[b])])
        for x,y in combinations([x for x in S if x not in (a,b)],2):
            v=(ev(Jf,x)*C[y]-ev(Jf,y)*C[x])%p
            assert v, (h,r,a,b,x,y)
            cc[k]+=1
            cp[k]=cp[k]*v%p

    for psi in S:
        U=[x for x in S if x!=psi]
        other={x:hull(-t for t in U if t!=x)[::-1] for x in U}
        F=[[0]*5 for k in (0,1)]
        for y in U:
            den=inv(C[y]*ev(hull(t for t in U if t!=y),y))
            for x in U:
                val=((ev(Jtab[x],y)-omega[x]*inv(omega[psi])*ev(Jtab[psi],y))
                     *C[x]*den)%p
                coef=conv([1,y],other[x])
                for k in (0,1):
                    F[k]=[(a+pow(y,k,p)*val*b)%p for a,b in zip(F[k],coef)]
        v=det([[0]*j+f+[0]*(3-j) for f in F for j in range(4)])
        assert v, (h,r,psi,F)
        k=int(psi==1)
        qc[k]+=1
        qp[k]=qp[k]*v%p

assert cc==[540,360] and cp==[797,528] and wg==[1103,1098]
assert qc==[120,30] and qp==[362,7]
print("DIRK14 grade-seven scalar hull:",cc,cp,wg)
print("DIRK14 grade-seven dead-kernel quartics:",qc,qp)

# Stage-seven repeated origin after the third roots clock.
# Reuse the split 1237 grade-seven scalar hull helpers.
def dot(xs,ys):
    return sum(x*y for x,y in zip(xs,ys)) % p

def tap(nodes,x,d,e=0):
    return {y:(ev(J(c),x)+c[2]*d+(c[3] if len(c)>3 else 0)*e) % p
            for y,c in card(nodes).items()}

count, product, guard = 0, 1, 1
for a,u,v,w in permutations(roots,4):
    g = lambda x:(5*x*x-5*a*x+a*a) % p
    T = {x:(x-a)*g(x) % p for x in (u,v,w)}
    assert all(T.values())
    guard = guard*T[u]*T[v]*T[w] % p
    du = u**3*inv(6) % p
    dv,dw = [du*T[x]*inv(T[u]) % p for x in (v,w)]
    assert du and dv and dw
    d = {0:0,u:du,v:dv,w:dw}
    ivu = inv(v-u)
    eu,ee = 3*u*inv(2) % p,(u+v+v**3*(v-2*u)*inv(12*dv)) % p
    ew = (eu*(v-w)+ee*(w-u))*ivu % p
    bv = tap((0,u,v),v,dv)
    zu,zv = u*inv(2) % p,dot(bv.values(),[d[x] for x in bv])*inv(dv) % p
    zw = (zu*(v-w)+zv*(w-u))*ivu % p
    bw = tap((0,u,v,w),w,dw,ew*dw)
    delta = (dot(bw.values(),[d[x] for x in bw])*inv(dw)-zw) % p
    assert delta, (a,u,v,w)
    count += 1
    product = product*delta % p
assert (count,product,guard) == (360,640,1012)
print("pinned stage-seven repeated origin:",count,product,guard)


# Living literal origin: first nonzero receiver's seven scalar nodes.
# Append to the shared split-1237 Lobatto replay.
C7 = card([0,*roots])
count, product = [0,0], [1,1]
for a in roots:
    for x in roots:
        v = ev(J(C7[x]),a)
        assert v, (a,x)
        k = int(x == a)
        count[k] += 1
        product[k] = product[k]*v % p
assert count == [30,6] and product == [170,153]
print("living-origin DIRK14 first-receiver cardinals:",count,product)

# Living-literal-origin h=1: genuine reflected weighted and hull roles.
mask_count, mask_prod = [0,0,0], [1,1,1]
cross_count, cross_prod, three_count, three_prod = 0,1,0,1
four_count, four_prod = 0,1
for r in roots:
    S = [x for x in roots if x != r]
    scalar = [0,r,*S]
    omega = {x:ev(J(f),r) for x,f in card(scalar).items()}
    assert all(omega[x] for x in [r,*S])
    weights = {
        x:inv(omega[x]*ev(hull(y for y in scalar if y != x),x)*
              ev(hull(y for y in S if y != x),x)) for x in S
    }
    for k in range(3):
        for T in combinations(S,k):
            L = hull(T)
            v = sum(weights[x]*ev(L,x) for x in S) % p
            assert v,(r,T)
            mask_count[k] += 1
            mask_prod[k] = mask_prod[k]*v % p

    H = J(hull([0,*S]))
    C = {x:ev(H,x) for x in S}
    Jtab = {x:J(f) for x,f in card([0,*S]).items()}
    assert all(C.values())
    for a,b in combinations(S,2):
        U = [x for x in S if x not in (a,b)]
        f0 = [(ev(Jtab[a],x)*inv(omega[a]*(a-b))+
               ev(Jtab[b],x)*inv(omega[b]*(b-a))) % p for x in U]
        ell = [(C[U[(i+1)%3]]*f0[(i+2)%3]-
                C[U[(i+2)%3]]*f0[(i+1)%3]) % p for i in range(3)]
        assert all(ell), (r,a,b)
        for l in ell:
            cross_count += 1
            cross_prod = cross_prod*l % p
        A = sum(l*x*C[x] for l,x in zip(ell,U)) % p
        B = sum(l*x*t for l,x,t in zip(ell,U,f0)) % p
        f = {x:(B*C[x]-A*t) % p for x,t in zip(U,f0)}
        f[b] = -sum(omega[x]*f[x] for x in U)*inv(omega[b]) % p
        v = sum(l*sum(t*ev(Jtab[y],x) for y,t in f.items())
                for l,x in zip(ell,U)) % p
        assert v, (r,a,b)
        three_count += 1
        three_prod = three_prod*v % p

    for psi in S:
        U = [x for x in S if x != psi]
        other = {x:hull(-t for t in U if t != x)[::-1] for x in U}
        F = [[0]*5 for k in (0,1)]
        for y in U:
            den = inv(C[y]*ev(hull(t for t in U if t != y),y))
            for x in U:
                v = ((ev(Jtab[x],y)-omega[x]*inv(omega[psi])*ev(Jtab[psi],y))
                     *C[x]*den) % p
                coef = conv([1,y],other[x])
                for k in (0,1):
                    F[k] = [(a+pow(y,k,p)*v*b) % p for a,b in zip(F[k],coef)]
        v = det([[0]*j+f+[0]*(3-j) for f in F for j in range(4)])
        assert v,(r,psi)
        four_count += 1
        four_prod = four_prod*v % p
assert mask_count == [6,30,60] and mask_prod == [1197,404,968]
assert (cross_count,cross_prod,three_count,three_prod) == (180,1158,60,552)
assert (four_count,four_prod) == (30,302)
print("living-origin DIRK14 reflected repeat masks:",mask_count,mask_prod)
print("living-origin DIRK14 three-active cross/kernel:",
      cross_count,cross_prod,three_count,three_prod)
print("living-origin DIRK14 four-active kernel:",four_count,four_prod)

# Two active doubles: first three clean proper measurements.
# Run after the shared 1237 Lobatto helpers (roots,hull,J,ev,det).
count, product = 0, 1
for a in roots:
    for U in combinations([x for x in roots if x != a],3):
        JP = J(hull([0,*U]))
        M = [[x*(x-a)*(5*x*x-5*a*x+a*a),
              x*(x-a)*(14*x**3-21*a*x*x+9*a*a*x-a**3),
              ev(JP,x)] for x in U]
        value = det(M)
        assert value, (a,U)
        count += 1
        product = product*value % p
assert (count,product) == (60,154)
print("live-origin stage-nine two active doubles:",count,product)

# Shared one-masked-fibre trace. Historical helper name retained.
def stage9_trace(a,t):
    m = [ev(J([0]*j+hull((0,a,t))),a) for j in range(4)]
    G = [m[1]*m[3]-m[2]**2,
         m[2]*m[1]-m[0]*m[3],
         m[0]*m[2]-m[1]**2]
    return lambda x:x*(x-a)*ev(G,x)%p

# Live-origin R=0, three distinct active copies without spare.
r0_nz_count, r0_nz_det, r0_nz_cross = 0,1,1
for r,omit in permutations(roots,2):
    U = [x for x in roots if x not in (r,omit)]
    JP = J(hull([0,*U]))
    M = []
    for x in U:
        q2 = x*(x-r)*(5*x*x-5*r*x+r*r)%p
        q3 = x*(x-r)*(14*x**3-21*r*x*x+9*r*r*x-r**3)%p
        M.append([q2,q3,x*q2,x*q3])
    dd = det(M)
    c = [det([[ev(JP,x) if i==j else v for i,v in enumerate(row)]
              for x,row in zip(U,M)]) for j in range(4)]
    zz = (c[0]*c[3]-c[1]*c[2]) % p
    assert dd and zz, (r,omit)
    r0_nz_count += 1
    r0_nz_det = r0_nz_det*dd % p
    r0_nz_cross = r0_nz_cross*zz % p
assert (r0_nz_count,r0_nz_det,r0_nz_cross) == (30,701,547)
print("R0 three active, nonzero fifth trace:",r0_nz_count,r0_nz_det,r0_nz_cross)

r0_z_count, r0_z_prod, r0_z_guard = [0,0],[1,1],1
for u,v,w,x in permutations(roots,4):
    T = (u,v,w)
    V = (0,u,v,w,x)
    C4 = card(V)
    W = {i:ev(J(C4[i]),x) for i in T}
    assert all(W.values())
    r0_z_guard = r0_z_guard*W[u]*W[v]*W[w] % p
    d = {i:inv(W[i]*ev(hull(j for j in T if i!=j),i)) for i in T}
    for t in T:
        z = sum((i-t)*ev(J(C4[i]),t)*d[i] for i in T if i!=t) % p
        assert z,(u,v,w,x,t)
        r0_z_count[0] += 1
        r0_z_prod[0] = r0_z_prod[0]*z % p
    for y in roots:
        if y in T or y==x:
            continue
        C5 = card((*V,y))
        a = [sum(i**k*ev(J(C5[i]),y)*d[i] for i in T) for k in (0,1)]
        b = [sum(i**k*C5[i][5]*d[i] for i in T) for k in (0,1)]
        z = (a[0]*b[1]-a[1]*b[0]) % p
        assert z,(u,v,w,x,y)
        r0_z_count[1] += 1
        r0_z_prod[1] = r0_z_prod[1]*z % p
assert r0_z_count == [1080,720] and r0_z_prod == [292,766] and r0_z_guard==207
print("R0 three active, zero fifth trace:",r0_z_count,r0_z_prod,r0_z_guard)

# Exactly two cubic-active blocks, three extra sites: independent raw t-pair.
# Reuse the living-origin stage-nine split-1237 trace helper.
two_act_count,two_act_prod,two_act_guard=0,[1,1],1
for r,t,x,y,w in permutations(roots,5):
    V=stage9_trace(r,t)
    U=(x,y,w)
    vx,vy,vw=(V(i) for i in U)
    assert vx and vy and vw
    two_act_guard=two_act_guard*vx*vy*vw%p
    K=J(hull((0,x,y,w)))
    f=[ev(K,i)*inv(V(i))%p for i in U]
    z0=(f[0]+(w-x)*(f[1]-f[0])*inv(y-x)-f[2])%p
    P=J(hull((0,t,x,y)))
    T=J(hull((0,t,x,y,w)))
    C2=card((x,y))
    L=sum(ev(C2[i],t)*ev(P,i)*inv(V(i)) for i in (x,y))%p
    C3=card(U)
    Q=sum(ev(C3[i],t)*ev(T,i)*inv(V(i)) for i in U)%p
    z1=(ev(P,t)*Q-ev(T,t)*L)%p
    assert z0 and z1,(r,t,x,y,w)
    two_act_count+=1
    two_act_prod=[a*b%p for a,b in zip(two_act_prod,(z0,z1))]
assert (two_act_count,two_act_prod,two_act_guard)==(720,[134,30],197)
print("two active/three extras: independent pair:",
      two_act_count,two_act_prod,two_act_guard)

# Append to the tracked split-1237 proof runner
# dirk14-twelve-dead-four-label-lobatto-replay.py at 260740a08.
def one_active_spare_last_column():
    count, zero_prod, seed_prod, pivot_prod, trace_prod = 0, 1, 1, 1, 1
    assert p == 1237 and len(roots) == 6
    for r, t in permutations(roots, 2):
        S = [x for x in roots if x != r]
        T0 = [0, *S]
        B = [x for x in S if x != t]
        T = [*T0, r]
        hd_t = ev(hull(x for x in T if x != t), t)
        hd_r = ev(hull(T0), r)
        full = card(T)
        omega_t, omega_r = (ev(J(full[x]), r) for x in (t, r))
        kappa = omega_r**2 * hd_r % p
        assert hd_t and hd_r and omega_t and omega_r and kappa
        cards, V = card(T0), stage9_trace(r, t)
        Lt = cards[t]
        JL = J(Lt)
        zero = (omega_t * (ev(JL, t) + omega_r - r + t) * hd_t - kappa) % p
        assert zero, ("zero seed", r, t)
        zero_prod = zero_prod * zero % p

        vx = {x: V(x) for x in B}
        assert all(vx.values()), (r, t, vx)
        trace_prod = trace_prod * prod(vx.values()) % p
        p0 = [sum(vx[x] * cards[x][j] for x in B) % p for j in range(6)]
        JP0 = J(p0)
        top = {x: inv(vx[x] * ev(hull(y for y in B if y != x), x)) for x in B}
        a = sum(top[x] * ev(JP0, x) for x in B) % p
        b = sum(top[x] * ev(JL, x) for x in B) % p
        assert b, ("slope pivot", r, t)
        s = -a * inv(b) % p
        LB = card(B)
        qt = sum(ev(LB[x], t) * (ev(JP0, x) + s * ev(JL, x)) * inv(vx[x])
                 for x in B) % p
        seed = (ev(JP0, t) + s * ev(JL, t) - s * qt) % p
        assert seed, ("nonzero seed", r, t)
        seed_prod = seed_prod * seed % p
        pivot_prod = pivot_prod * b % p
        count += 1
    receipt = (count, zero_prod, seed_prod, pivot_prod, trace_prod)
    assert receipt == (30, 859, 565, 1166, 733)
    print("one active/three extras: last-column residuals/guards:", *receipt)


one_active_spare_last_column()

# Passive last-column masks for one active cubic, one endpoint and two proper extras.
def one_active_endpoint_passive():
    from itertools import combinations, permutations

    assert p == 1237 and len(roots) == 6
    def sc(f,a):
        return [a*c % p for c in f]
    def add(f,g):
        return [((f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0))%p
                for i in range(max(len(f),len(g)))]
    def arg(L,x):
        return prod(x-y for y in L if y!=x) % p
    def dd(L,values):
        return sum(values(x)*inv(arg(L,x)) for x in L) % p
    def interp(L,values):
        q=[]
        for x,C in card(L).items():
            q=add(q,sc(C,values(x)))
        return q
    def Q(r,x):
        return [(5*x*x-5*r*x+r*r)%p,(14*x**3-21*r*x*x+9*r*r*x-r**3)%p]
    def fresult(f,g):
        a,b=len(f)-1,len(g)-1
        return det([[0]*i+f+[0]*(b-1-i) for i in range(b)]
                  +[[0]*i+g+[0]*(a-1-i) for i in range(a)])
    def binary(U,L,R):
        f=[0]*(len(U)-1+len(L(U[0])))
        for x in U:
            g=sc(L(x),inv(arg(U,x)))
            for y in U:
                if y!=x:g=conv(g,R(y))
            f=add(f,g)
        return f

    aligned=[1,1,1]
    aligned_n=[0,0,0]
    cyclic=[1,1,1,1,1,1]
    cyclic_n=0
    for r in roots:
        S=[x for x in roots if x!=r]
        T=[0]+S
        c0=card([r]+T)
        omega={x:ev(J(c0[x]),r) for x in S}
        assert all(omega.values())
        for eta in (0,1):
            W=lambda x:sc(Q(r,x),x*(x-r)*inv(x-eta))
            V=[J(interp(T,lambda x:W(x)[j] if x else 0)) for j in (0,1)]
            F=lambda x:[ev(v,x) for v in V]
            gates=[binary(U,F,W) for U in list(combinations(S,4))[:2]]
            z=fresult(*gates)
            assert z,(r,eta)
            aligned_n[eta+1]+=1
            aligned[eta+1]=aligned[eta+1]*z%p
        for t in S:
            B=[x for x in S if x!=t]
            K=J(hull([0]+B))
            L=lambda x:[ev(K,x)*inv(x*(x-r)) % p]
            gates=[binary(U,L,lambda x:Q(r,x)) for U in list(combinations(B,3))[:2]]
            z=fresult(*gates)
            assert z,(r,t)
            aligned_n[0]+=1
            aligned[0]=aligned[0]*z%p

            U={x:omega[x]*arg([r]+T,x) %p for x in S}
            c=[sum(x**k*inv(U[x]*arg(B,x)) for x in B)%p for k in (0,1)]
            M=lambda x:(c[0]*x-c[1])%p
            theta={x:M(x)*inv(omega[x]*arg(S,x))%p for x in S}
            assert all(c) and all(M(x) for x in [0,1]+S)
            V0=J(interp(T,lambda x:theta[x] if x in B else 0))
            Jt=J(card(T)[t])
            zero=dd(B[:3],lambda x:ev(K,x)*inv((x-t)*theta[x]))
            a=dd(B,lambda x:ev(Jt,x)*inv(theta[x]))
            b=-dd(B,lambda x:ev(V0,x)*inv(theta[x]))*inv(a)%p
            jp=add(V0,sc(Jt,b))
            q=interp(B[:3],lambda x:ev(jp,x)*inv(theta[x]))
            seed=(ev(jp,t)-b*ev(q,t))%p
            rr=[]
            eguard=dd(T,lambda x:theta.get(x,0))
            for eta in (0,1):
                psi={x:theta[x]*inv(x-eta)%p for x in S}
                l0=dd(T,lambda x:psi.get(x,0))
                l1=dd(T,lambda x:x*psi.get(x,0))
                R=lambda x:(l1-l0*x)%p
                assert R(eta)==eguard
                V=interp(T,lambda x:R(x)*psi.get(x,0))
                assert V[-1]==0
                Jp=J(conv([-t,1],V[:-1]))
                rr.append(dd(S,lambda x:ev(Jp,x)*inv(psi[x])))
            vals=[zero,a,seed,rr[0],eguard,rr[1]]
            assert all(vals),(r,t,vals)
            cyclic_n+=1
            cyclic=[x*y%p for x,y in zip(cyclic,vals)]
    assert aligned_n==[30,6,6] and aligned==[731,1184,168]
    assert cyclic_n==30 and cyclic==[221,225,344,977,31,528]
    print("passive last-column aligned:",aligned_n,aligned)
    print("passive last-column rank three:",cyclic_n,cyclic)

one_active_endpoint_passive()
