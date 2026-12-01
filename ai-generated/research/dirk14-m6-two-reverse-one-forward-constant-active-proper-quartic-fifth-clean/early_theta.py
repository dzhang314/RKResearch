#!/usr/bin/env python3
"""Early theta: true forced fourth head, complete quotient and two ideal checks."""
from flint import fmpz_mod_poly_ctx, fmpz_mpoly_ctx
from itertools import combinations
D=[1,-27,225,-825,1485,-1287,429]
from math import isqrt

def symbolic_div(f,a,C):
    out=[C.constant(0)]*(len(f)-1)
    out[-1]=C.constant(1)*f[-1]
    for j in range(len(out)-2,-1,-1):out[j]=f[j+1]+a*out[j+1]
    return out

# Exact universal guards in the characteristic-zero integral polynomial ring.
C=fmpz_mpoly_ctx.get(("a","theta","r"))
a,th,r=C.gens()
Q=symbolic_div(symbolic_div(D,a,C),th,C)
h=1+r*r-4*r;g=-r*(1+r); H4=h**4; xyz=(h,r*h,g)
W=3*g**4-4*(1+r)*g**3*h+6*r*g*g*h*h; arb=r**3*(2-r)
guards=[r**3*(r-2)**2*(r-1)*H4,r**3*(r-1)*(2*r-1)**2*H4,r**3*(r-1)*(r+1)]
for i,den in enumerate(xyz):
    E=[sum(Q[j]*(th*b)**j*den**(4-j) for j in range(5)) for b in xyz]
    G=(W*E[1]-arb*H4*E[2],(2*r-1)*H4*E[2]-W*E[0],(2*r-1)*E[1]-arb*E[0])[i]
    N,R=divmod(G,guards[i])
    assert R.is_zero() and N.degrees()[2]==(7,7,8)[i]
print("integer exact first-three G_i divisions: residual degrees 7,7,8")

def rank_cols(cols,n,p):
    m=[list(row) for row in zip(*cols)]
    j0=0
    for j in range(len(m[0])):
        i=next((i for i in range(j0,n) if m[i][j]),None)
        if i is None:continue
        if i!=j0:m[i],m[j0]=m[j0],m[i]
        z=pow(m[j0][j],-1,p)
        for i in range(j0+1,n):
            w=m[i][j]*z%p
            if w:
                for k in range(j,len(m[0])):m[i][k]=(m[i][k]-w*m[j0][k])%p
        j0+=1
        if j0==n:return j0
    return j0

for p in (202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1)) and (429*2*3*5*7)%p
    C=fmpz_mod_poly_ctx(p);r=C.gen()
    Dp=C(D);roots=[i for i in range(p) if int(Dp(i))==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    h=1+r*r-4*r;g=-r*(1+r)
    xyz=(h,r*h,g)
    H4=h**4
    W=3*g**4-4*(1+r)*g**3*h+6*r*g*g*h*h
    arb=r**3*(2-r)
    guards=[r**3*(r-2)**2*(r-1)*H4,r**3*(r-1)*(2*r-1)**2*H4,r**3*(r-1)*(r+1)]
    fails=[];rows=[0]*3
    for a in roots:
        for th in roots:
            if a==th:continue
            Q=(Dp//(r-a))//(r-th)
            assert Q*(r-a)*(r-th)==Dp
            for i,den in enumerate(xyz):
                E=[sum(int(Q[j])*(th*b)**j*den**(4-j) for j in range(5)) for b in xyz]
                G=(W*E[1]-arb*H4*E[2],(2*r-1)*H4*E[2]-W*E[0],(2*r-1)*E[1]-arb*E[0])[i]
                N,rem=divmod(G,guards[i])
                assert rem.is_zero() and N.degree()==(7,7,8)[i]
                M=N*pow(int(N[N.degree()]),-1,p)
                def inv(t,who):
                    res=t%M
                    if res.gcd(M).degree()!=0:raise RuntimeError(who,list(int(v) for v in res.gcd(M).coeffs()))
                    h=res.inverse_mod(M)
                    assert (h*res%M).is_one()
                    return h
                def mul(F,G):
                    out=[C([0]) for _ in range(len(F)+len(G)-1)]
                    for j,x in enumerate(F):
                        for k,y in enumerate(G):out[j+k]=(out[j+k]+x*y)%M
                    return out
                def ev(F,z):
                    out=C([0])
                    for f in F[::-1]:out=(out*z+f)%M
                    return out
                def Int(F,k):
                    return sum(t*(-pow(a,m+k+2,p)*pow((m+k+1)*(m+k+2),-1,p)%p)
                               for m,t in enumerate(F))%M
                try:
                    d=inv(den,"initial denominator")
                    xyz0=[th*b*d%M for b in xyz]
                    qpoly=[C([int(Q[j])]) for j in range(5)]
                    vals=[ev(qpoly,b) for b in xyz0]
                    if i==0:
                        vals[0]=vals[1]*(2*r-1)*inv(arb,"inverse ratio")%M
                    elif i==1:
                        vals[1]=vals[0]*arb*inv(2*r-1,"first ratio")%M
                    else:
                        vals[2]=vals[0]*W*inv((2*r-1)*H4,"third ratio")%M
                    P4=[C([0]),C([1])]
                    for b in xyz0:P4=mul(P4,[-b,C([1])])
                    t=Int(P4,1)*inv(Int(P4,0),"forced t denominator")%M
                    U=xyz0+[t]
                    Ws=vals+[ev(qpoly,t)]
                    # Exact anchored scalar interpolants on four actual heads.
                    P=[C([0]) for _ in range(5)]
                    for j,x in enumerate(U):
                        f=[C([0]),C([1])]
                        H=x
                        for k,y in enumerate(U):
                            if k!=j:
                                f=mul(f,[-y,C([1])]);H=H*(x-y)%M
                        v=Ws[j]*inv(H,"anchor grid")%M
                        P=[(c+v*g)%M for c,g in zip(P,f)]
                    assert all(ev(P,x)==w for x,w in zip(U,Ws))
                    J=[C([0])]+[c*pow(j+1,-1,p)%M for j,c in enumerate(P)]
                    R=[ev(J,x) for x in U]
                    GG=M
                    minors=[]
                    for j,k,l in combinations(range(4),3):
                        v=(Ws[j]*Ws[k]*R[l]*(U[k]-U[j])
                           +Ws[k]*Ws[l]*R[j]*(U[l]-U[k])
                           +Ws[j]*Ws[l]*R[k]*(U[j]-U[l]))%M
                        GG=GG.gcd(v)
                        minors.append(v)
                    e=M.degree();cols=[]
                    for v in minors:
                        for j in range(e):
                            acc=v*r**j%M
                            cols.append([int(acc[k]) for k in range(e)])
                    assert rank_cols(cols,e,p)==(e if GG.degree()==0 else e-GG.degree())
                    if GG.degree()!=0:fails.append((a,th,i,"contact",GG.degree(),[int(z) for z in GG.coeffs()]))
                    else:rows[i]+=1
                except RuntimeError as e:
                    fails.append((a,th,i,*e.args))
    assert rows==[30,30,30] and not fails
    print(p,"all 90 earlier-theta charts: guarded units, four minors, Euclidean gcd and expanded ideal rank agree",flush=True)
