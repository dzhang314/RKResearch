"""Exact reflected leading-triple and fifth-row copy guards for DIRK14."""
from itertools import permutations
from math import isqrt

p=100279
proper=[26138,39768,49844,50436,60512,74142]
D=[1,-27,225,-825,1485,-1287,429]
assert all(p%k for k in range(2,isqrt(p)+1))

inv=[0]*p
inv[1]=1
for j in range(2,p):inv[j]=-(p//j)*inv[p%j]%p

def I(x):
    x%=p
    assert x
    return inv[x]

def hull(xs):
    f=[1]
    for x in xs:
        f=[(-x*(f[j] if j<len(f) else 0)+(f[j-1] if j else 0))%p
           for j in range(len(f)+1)]
    return f

def at(f,x):
    out=0
    for a in reversed(f):out=(out*x+a)%p
    return out

def J(f):return [0]+[a*I(j+1)%p for j,a in enumerate(f)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def card(xs):
    polys=[]
    for x in xs:
        h=hull([y for y in xs if y!=x])
        i=I(at(h,x))
        polys.append([a*i%p for a in h])
    return polys

def det(A):
    n=len(A)
    A=[[x%p for x in row] for row in A]
    out=1
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return 0
        if i!=j:A[i],A[j],out=A[j],A[i],-out
        v=A[j][j]
        out=out*v%p
        for i in range(j+1,n):
            k=A[i][j]*I(v)%p
            for z in range(j,n):A[i][z]=(A[i][z]-k*A[j][z])%p
    return out

def interp(values):
    m=len(values)
    xs=list(range(1,m+1))
    cols=card(xs)
    return [sum(c[j]*b for c,b in zip(cols,values))%p for j in range(m)]

assert len(set(proper)|{0,1})==8
assert [429*x%p for x in hull(proper)]==[x%p for x in D]
counts=[0,0,0]
products=[1,1,1]
clean_count=0
clean_product=1
for h,R in permutations(proper,2):
    shared=[1]+[x for x in proper if x not in (h,R)]
    support=[0,R]+shared
    omega={}
    Hprime={}
    for x in shared:
        f=hull([t for t in support if t!=x])
        omega[x]=at(J(f),R)*I(at(f,x))%p
        Hprime[x]=at(hull([t for t in shared if t!=x]),x)
        assert omega[x] and Hprime[x]
    for u,v,w in permutations(shared,3):
        Qv=card([0,u,v]); JQv=[at(J(f),v) for f in Qv]
        Qw=card([0,u,v,w]); JQw=[at(J(f),w) for f in Qw]
        phi=card([u,v,w])
        base=omega[u]*Hprime[u]*pow(u,3,p)*I(6)%p
        clean={x:base*I(omega[x]*Hprime[x])%p for x in shared}
        following=[t for t in shared if t not in (u,v,w)]
        assert len(following)==2
        for matched,mu in enumerate((u,v,w)):
            for x in following:
                slots=[0,u,v,w,mu,x]
                cp=[[pow(t,i,p) for t in slots] for i in range(5)]
                L=[at(f,x) for f in phi]
                Fvalues=[]
                Gvalues=[]
                for q in range(1,7):
                    Delta={}
                    for z in shared:
                        Delta[z]=clean[z]*(1 if z==mu else q)%p if mu==u \
                                  else clean[z]*(I(q) if z==mu else 1)%p
                    du,dv,dw,dx=[Delta[y] for y in (u,v,w,x)]
                    ds=[0,du,dv,dw,0,dx]
                    row0=[0]*5
                    row1=[u*I(2)%p,u*I(2)%p,0,0,0]
                    row2=[(j+dv*f[2])%p for j,f in zip(JQv,Qv)]+[0,0]
                    Eu=(dot(row1,cp[3][:5])-pow(u,4,p)*I(4))%p
                    Ev=(dot(row2,cp[3][:5])-pow(v,4,p)*I(4))%p
                    Zu,Zv=dot(row1,ds[:5]),dot(row2,ds[:5])
                    def ratio_extend(y,Eu,Ev):
                        return ((v-y)*Eu*I(du)+(y-u)*Ev*I(dv))*I(v-u)*Delta[y]%p
                    Ew,Zw=ratio_extend(w,Eu,Ev),ratio_extend(w,Zu,Zv)
                    row3=[(j+dw*f[2]+Ew*f[3])%p for j,f in zip(JQw,Qw)]+[0]
                    first=(dot(row3,ds[:5])-Zw)%p
                    fclear=first*pow(q,matched,p)%p
                    if q==1:
                        assert fclear
                        if matched==0 and x==following[0]:
                            # The split disappears at q=1.  Recover the clean
                            # 5x5 augmented determinant by its 4x4 Schur pivot.
                            Vand=det([row[:4] for row in cp[:4]])
                            z=-Vand*fclear%p
                            assert z
                            clean_count+=1
                            clean_product=clean_product*z%p
                    Fvalues.append(fclear)
                    # Actual duplicate physical row. Its entire F4 read is zero
                    # after the causal shear, not just the cubic part.
                    row4=[at(J(f),mu) for f in Qw]+[0]
                    mu_i=matched+1
                    early=-sum(row4[j]*ds[j] for j in range(4) if j!=mu_i)*I(Delta[mu])%p
                    row4[4]=(row4[mu_i]-early)%p
                    row4[mu_i]=early
                    rows=[row0,row1,row2,row3,row4]
                    K=[dot(row,[t*d%p for t,d in zip(slots[:5],ds[:5])]) for row in rows]
                    E5=[(dot(row,cp[4][:5])-pow(slots[j],5,p)*I(5))%p
                        for j,row in enumerate(rows)]
                    def next_target(profile):
                        ratios=[(profile[j]+((I(q)-1)*profile[4] if j==mu_i else 0))*I(Delta[y])%p
                                for j,y in enumerate([u,v,w],1)]
                        return dot(L,ratios)*dx%p
                    Ex,Zx=ratio_extend(x,Eu,Ev),ratio_extend(x,Zu,Zv)
                    rhs=[x,x*x*I(2),(x**3*I(3)+dx),
                         x**4*I(4)+Ex,x**5*I(5)+next_target(E5),
                         Zx,next_target(K)]
                    rows=cp+[ds,[t*d%p for t,d in zip(slots,ds)]]
                    g=det([y+[c] for y,c in zip(rows,rhs)])
                    Gvalues.append(g*(1 if matched==0 else q*q)%p)
                F=interp(Fvalues[:3])
                G=interp(Gvalues[:5])
                assert [at(F,q) for q in (4,5,6)]==Fvalues[3:]
                assert at(G,6)==Gvalues[5]
                # For matched==2 this is also the inactive-copy read:
                # evaluate F_*(1/t) at t=0 with the live w pure reads zero.
                c=I(F[2]) # degree exactly 2, leading coefficient unit
                f0,f1=F[0]*c%p,F[1]*c%p
                for j in (4,3,2):
                    G[j-1]=(G[j-1]-G[j]*f1)%p
                    G[j-2]=(G[j-2]-G[j]*f0)%p
                a,b=G[:2]
                detmul=(a*a-a*b*f1+b*b*f0)%p
                assert detmul,(h,R,u,v,w,mu,x)
                counts[matched]+=1
                products[matched]=products[matched]*detmul%p
assert (clean_count,clean_product)==(1800,60978)
print("clean actual three-row counts and product:",clean_count,clean_product)
assert counts==[3600,3600,3600] and products==[95111,95111,95111]
print("fifth-physical-row local quotient counts and products:", counts,products,products[0]*products[1]*products[2]%p)
