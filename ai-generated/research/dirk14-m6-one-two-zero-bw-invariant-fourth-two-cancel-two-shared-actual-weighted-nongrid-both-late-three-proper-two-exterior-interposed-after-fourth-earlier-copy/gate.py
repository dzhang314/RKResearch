#!/usr/bin/env python3
"""True first exterior after weighted fourth: the three nongrid-earlier orders."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations,product
from math import prod
from sys import argv
from pathlib import Path
from os import environ,pathsep
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-three-proper-two-exterior-first-copy-fourth'))
f=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
       sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
q=parse(f.read_text(),filename=str(f))
assert isinstance(q.body[-1],For) and not any(isinstance(t,For) for t in q.body[:-1])
J4=ModuleType('prior_clock_ring');J4.__file__=str(f)
exec(compile(Module(body=q.body[:-1],type_ignores=q.type_ignores),str(f),'exec'),J4.__dict__)
J,C=J4.J,J4.C
if direct:E,RR=J4.E,J4.RR
else:from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

# Exact support bounds used for the padded V determinants.
# The refined first-determinant bounds after its two valuation
# cancelations are paid in the written proof.
def mink(a,b):return {(i+k,j+l) for i,j in a for k,l in b}
def shifted(a,i,j):return {(x-i,y-j) for x,y in a if x>=i and y>=j}
S={(1,0),(0,1),(1,1)}; A={(0,0),(1,0),(0,1)}
F=mink(S,A)|{(0,1),(1,1),(2,1)}
B0=mink({(1,1)},A)
HX=mink(F,F)|mink(B0,S)
H1=mink(mink(F,F),A)|mink(mink(B0,A),S)
Qset=tuple(F|u for u in (mink(A,{(1,0),(0,1)}),
                       mink({(1,0)},mink(A,{(0,0),(0,1)})),
                       mink({(0,1)},mink(A,{(0,0),(1,0)}))))
assert all(x==F for x in Qset)
H2=mink(mink(F,mink(F,F)),mink(HX,HX))
def allowed_degrees(x,y,m,n):
    def cr(s,k):return tuple({i for i,j in s if j==h} for h in range(k,-1,-1))
    rows=J.syl_rows(cr(x,m),cr(y,n),set())
    u=[{0}]+[set()]*((1<<len(rows))-1)
    for mask in range(1,len(u)):
        ids=[i for i in range(len(rows)) if mask>>i&1]; r=len(ids)-1
        u[mask]={a+b for i in ids for a in u[mask^(1<<i)] for b in rows[r][i]}
    return min(u[-1]),max(u[-1])
assert allowed_degrees(F,H1,2,5)==(2,17)
assert allowed_degrees(F,H2,2,14)==(7,49)
assert max(i+j for i,j in H1)==7 and max(i for i,j in H1)==5
print('Fixed characteristic-zero support bounds checked before valuation refunds.')

def syl(f,g,a,b,zero):
    assert f.degree()<=a and g.degree()<=b
    return J.syl_rows(tuple(f[i] for i in range(a,-1,-1)),
                      tuple(g[i] for i in range(b,-1,-1)),zero)
def padded(K,f,g,m,n):
    a,b=f.degree(),g.degree()
    if not direct and m+n<=25: return J.gaussdet(K,syl(f,g,m,n,K(0)))
    if a<0 or b<0 or (a<m and b<n):return K(0)
    if a<m:return ((-1)**(m*n))*padded(K,g,f,n,m)
    accum=f[m]**(n-b)
    while g.degree()>0:
        r=f.rem(g) if direct else f%g
        if r.degree()<0:return K(0)
        a,b,c=f.degree(),g.degree(),r.degree()
        accum=accum*((-1)**(a*b))*g[b]**(a-c)
        f,g=g,r
    return accum*g[0]**f.degree()
def detring(R,rows):
    n=len(rows); out=[R(1)]+[R(0)]*((1<<n)-1)
    for r in range(1,1<<n):
        cols=[i for i in range(n) if r>>i&1]
        pos=len(cols)-1
        out[r]=sum((-1)**(pos-j)*rows[pos][i]*out[r^(1<<i)] for j,i in enumerate(cols))
    return out[-1]
def basis(K,ts,anchored):
    one,zero=K(1),K(0)
    factors=[]
    for t in ts:
        coeff=[one]; den=t if anchored else one
        for s in ts:
            if s==t:continue
            coeff=[(coeff[i-1] if i else zero)-s*(coeff[i] if i<len(coeff) else zero) for i in range(len(coeff)+1)]
            den=den*(t-s)
        factors.append(tuple(v/den for v in coeff))
    if direct and anchored:
        n=len(ts)
        A=[[t**(i+1) for t in ts]+[K(int(j==i)) for j in range(n)] for i in range(n)]
        for i in range(n):
            v=one/A[i][i]
            A[i]=[x*v for x in A[i]]
            for j in range(n):
                if i==j:continue
                v=A[j][i]
                A[j]=[x-v*y for x,y in zip(A[j],A[i])]
        out=tuple(tuple(r[n:]) for r in A)
        assert out==tuple(factors)
        return out
    return tuple(factors)
def taps(M,rhs):
    return tuple(sum(x*y for x,y in zip(rhs,r)) for r in M)
def at(p,t):
    u=0
    for v in reversed(p):u=u*t+v
    return u
def interp(L,vs):
    return tuple(sum(q*v[i] for q,v in zip(vs,L)) for i in range(len(L)))

def clockdata(K,R,ap,bp,cp,mode):
    one=K(1);zero=K(0);V=R([zero,one]);zz=R(0)
    proper=(ap,bp,cp); ns=list(proper); ns.insert(mode,one)
    a,b,c,s=ns
    ts=tuple(ns[:3]); ns=tuple(ns);e=a**3/6
    M3=basis(K,ts,True); M4=basis(K,ns,True)
    L3=basis(K,ts,False); L2=basis(K,ts[:2],False); LP=basis(K,proper,False)
    m=taps(M4,tuple(s**k/k for k in range(2,6)))
    q=[zero,one]
    for t in ns:q=[(q[i-1] if i else zero)-t*(q[i] if i<len(q) else zero) for i in range(len(q)+1)]
    pr=tuple(-at(tuple([zero]+[v/(i+1) for i,v in enumerate(q)]),t)/(t-one) for t in proper)
    def lifted(x):return R([x])
    def first(U):
        T=(b**3/6-U)/(a*(b-a)); delta=b/2-T*a/b
        L=interp(L2,(3*a*U/2,U*(a+b)+b**3*(b-2*a)/12))
        H=interp(L2,(a*U/2,U*delta+e*T))
        Y=taps(M3,(lifted(U*c*c/2),V*U+U*c**3/3,V*at(L,c)+U*c**4/4))
        ds=(lifted(e),lifted(U),V)
        F=sum(v*w for v,w in zip(Y,ds))-V*at(H,c)
        return F,Y,ds,T,delta,L,H
    def build(U):
        F,Y,ds,T,delta,L,H=first(U)
        Uv=V*U
        Z5=interp(L3,(Uv*(9*a*a/5),V*(T*a**4+delta*b**4-b**5/5),sum(y*t**4 for y,t in zip(Y,ts))-U*c**5/5))
        K1=interp(L3,(Uv*(a*a/2),V*(U*delta*b+e*T*a),sum(y*v*t for y,v,t in zip(Y,ds,ts))))
        Hg=V*at(H,s)
        def signed1(X):return at(K1,X)-V*(X*at(H,X))
        g1=taps(M4,(zz,Uv,V*at(L,s),at(Z5,s)))
        M0=sum(d*m*(t-s) for d,m,t in zip(ds,m,ts))
        B0=Uv*M0
        B1=sum(x*d*(t-s) for x,d,t in zip(g1,ds,ts))-signed1(s)
        G0=sum(d*m for d,m in zip(ds,m))
        G1=sum(x*d for x,d in zip(g1,ds))+Uv*m[-1]-Hg
        G2=g1[-1]
        H1=B1**2*G0-B1*M0*G1+Uv*M0**2*G2
        XY=tuple(taps(M4,(zz,Uv if i==0 else zz,V*L[i] if i<2 else zz,Z5[i])) for i in range(3))
        hx=tuple(B1*((K1[i] if i<3 else zz)-(V*H[i-1] if 1<=i<=2 else zz)-
                sum(d*((XY[i][j]*t if i<3 else zz)-(XY[i-1][j] if i else zz))
                       for j,(d,t) in enumerate(zip(ds,ts))))+
                B0*((XY[i][-1]*s if i<3 else zz)-(XY[i-1][-1] if i else zz)) for i in range(4))
        if mode==0:
            qt=(-M0*V*pr[0],-M0*(U*pr[1]),B1*pr[2])
        elif mode==1:
            qt=(-M0*V*(U*pr[0]),-M0*(U*e*pr[1]),B1*(e*pr[2]))
        else:
            qt=(-M0*V*(U*pr[0]),-M0*V*(e*pr[1]),B1*(e*pr[2]))
        qx=interp(LP,qt)
        H2=detring(R,J.syl_rows(tuple(reversed(qx)),tuple(reversed(hx)),zz))
        assert H1.degree()<=5 and H2.degree()<=14
        return F,H1,H2
    return first,build
def ipdata(K,R,m):
    return basis(K,tuple(K(i) for i in range(1,m+1)),False)
def unipt(R,mat,vals):
    return R([sum(v*r[j] for v,r in zip(vals,mat)) for j in range(len(mat))])
def fshift(R,f,k,n):
    return R([f[i] for i in range(k,n+1)])
def affin_div(K,R,f,ll,lc,n):
    co=[f[i] for i in range(n+1)]
    a=K(1)/lc; u=[]
    for j in range(n,0,-1):
        w=co[j]*a
        u.append(w)
        co[j-1]-=ll*w
    assert co[0]==K(0)
    return R(u[::-1])

for p in (202751,202987):
    if direct:
        nodes=E.set_prime(p,True); RR.init(E,p,(0,1))
    else:
        RP=fmpz_mod_poly_ctx(p)
        u,fs=RP(list(C.D)).factor()
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,m in fs))
    parts={q:J.get_parts(p,nodes,q) for q in combinations(nodes,3)}
    for mode in range(3):
        count=0; gl=[1]*9
        for a0,b0,c0 in permutations(nodes,3):
            for f in parts[tuple(sorted((a0,b0,c0)))]:
                if direct:
                    k=len(f)-1; RR.init(E,p,f)
                    K,R,z=RR.B,RR.Poly,RR.B((0,1))
                    def norm(r):return r.norm()%p
                else:
                    k=f.degree()
                    K=fq_default_ctx(modulus=f,var='z',check_prime=False,check_modulus=False)
                    R,z=fq_default_poly_ctx(K),K.gen()
                    def norm(r):return int(r**((p**k-1)//(p-1)))%p
                a,b,c=(K(t)/z for t in (a0,b0,c0)); zero=K(0);one=K(1)
                first,build=clockdata(K,R,a,b,c,mode)
                F0,Fp,Fm=(first(v)[0] for v in map(K,(0,1,-1)))
                f2a=F0[2]; f2b=Fp[2]-f2a
                small=F0[1]
                large=(Fp[1]+Fm[1])/2-small
                assert all(t!=zero for t in (f2a,f2b,small,large))
                u=-f2a/f2b
                Fl,Hl,Jl=build(u)
                assert Fl[2]==zero and Fl[1]!=zero
                v=-Fl[0]/Fl[1]
                bad=Hl(v) if Hl(v)!=zero else Jl(v)
                assert bad!=zero
                ip1=ipdata(K,R,17); ip2=ipdata(K,R,50)
                vals=[[],[]]
                for i in range(1,51):
                    F,H,J2=build(K(i))
                    if i<=17:vals[0].append(padded(K,F,H,2,5))
                    vals[1].append(padded(K,F,J2,2,14))
                R1,R2=(unipt(R,m,v) for m,v in zip((ip1,ip2),vals))
                assert R1.degree()==16 and R2.degree()<=49
                assert all(q[i]==zero for q in (R1,R2) for i in range(3))
                P1=affin_div(K,R,fshift(R,R1,3,16),f2a,f2b,13)
                n=padded(K,P1,R2,12,49)
                assert P1.degree()==12 and n!=zero
                values=(f2a,f2b,small,large,Fl[1],bad,R1[16],P1[12],n)
                assert all(t!=zero for t in values)
                gl=[u*norm(v)%p for u,v in zip(gl,values)]
                count+=k
        assert count==360 and all(gl)
        print(p,mode,count,'complete cubic places; valuation, exceptional, leading and final padded norms:',*gl,flush=True)

