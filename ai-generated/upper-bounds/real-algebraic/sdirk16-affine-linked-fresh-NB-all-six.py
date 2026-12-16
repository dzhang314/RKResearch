#!/usr/bin/env python3
"""Exact scalar certificate: N_B=0, all six literal roles."""
assert __debug__
from pathlib import Path
from runpy import run_path
from sympy import Poly, symbols
p=1019
HEAD=(600,933,873,734)
def inv(a):return pow(a%p,-1,p)
def P(A):return [x%p for x in A]
def add(*As):
    L=max(len(A)for A in As);V=[0]*L
    for A in As:
        for k,v in enumerate(A):V[k]=(V[k]+v)%p
    return V
def scale(A,d):return P([a*d for a in A])
def sub(A,B):return add(A,scale(B,-1))
def mul(A,B):
    q=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):q[i+j]+=x*y
    return P(q)
def ev(A,x):
    z=0
    for v in A[::-1]:z=(z*x+v)%p
    return z
def hull(r):
    A=[1]
    for x in r:A=mul(A,[-x,1])
    return A
def hull2(v,w):return P([v*w,-v-w,1])
def diff(A):return P([a*i for i,a in enumerate(A)][1:])
def mu(A):return sub([0]+P([a*inv(i+1)for i,a in enumerate(A)]),A)
def quo(A,B):
    A=A[:];n=len(B)-1;t=[0]*(len(A)-n)
    assert B[-1]==1
    while len(A)>n:
      i=len(A)-1-n;c=A.pop();t[i]=c
      for j in range(n):A[i+j]=(A[i+j]-c*B[j])%p
    assert not any(A)
    return t
def det(A):
    A=[r[:]for r in A];n=len(A);D=1
    for i in range(n):
        j=next((j for j in range(i,n)if A[j][i]),None)
        if j is None:return 0
        if j!=i:A[i],A[j]=A[j],A[i];D=-D
        z=A[i][i];D=D*z%p;v=inv(z);row=A[i]
        for j in range(i+1,n):
            w=A[j][i]*v%p
            if w:
              r=A[j]
              for k in range(i+1,n):r[k]=(r[k]-w*row[k])%p
    return D%p
def syl(A,B):
    n,m=len(A)-1,len(B)-1
    return det([[0]*i+S[::-1]+[0]*(n0-i-1)for S,n0 in ((A,m),(B,n))for i in range(n0)])
def itp(xs,D):
    R=[0];F=[1];D=list(D)
    for j,x in enumerate(xs):
        R=add(R,scale(F,D[0]))
        if j<len(xs)-1:
            D=P([(D[i+1]-D[i])*inv(xs[i+j+1]-xs[i])for i in range(len(D)-1)])
            F=mul(F,[-x,1])
    return R

def scalar_head():
    v,w,z,H=HEAD
    P0=hull([1-v*inv(H),1-w*inv(H),1-z*inv(H)])
    m=P([sum(c*inv(k+j+1)for k,c in enumerate(P0))*pow(H,j,p)for j in range(7)])
    rows=[m[j:j+5]for j in range(3)]+[
         P([m[i+j+1]*inv(j+1)for j in range(5)])for i in range(2)]
    D=det(rows)
    assert D==274
    d=inv(D)
    def solve(B):
        return P([det([[B[i]if k==j else rows[i][k]for k in range(5)]
                      for i in range(5)])*d for j in range(5)])
    return m,list(map(solve,([1,0,0,1,0],[0,1,0,0,1],[0,0,1,0,0])))
def make_frame(a,m,Rbasis,t,i,head_only=False):
    b=(2*a-1)%p;Do=(a**3-7*a*a+10*a-2)%p;S=(a*a-4*a+2)%p
    e=(4*a**3-24*a*a+39*a-17)%p;H=(a-3)*(a-2)**2*(a-1)**3%p;h=(3*a-5)%p
    old=[1,a,b];tau,site=old[t],old[i];Qt=hull([old[j]for j in range(3) if j!=t]);Q=mul(Qt,[-tau,1])
    sm=lambda A:sum(a*b for a,b in zip(A,m))%p
    q0,q1,q2,q3=[sm([0]*j+Q)for j in range(4)]
    Fn=(a-1)**2*S*e%p;cs=3*S*Do%p
    beta=(Do,Do*S,S)[t];ibeta=inv(beta)
    Kn=sub(scale([-2,4,-1],Do),scale(hull2(1,a),2*h))
    h0=Kn[2]-3*Do
    C= P([cs+3*S*Kn[1]*inv(2)+S*h0+h0,S*Kn[2]-h0])
    f=mu(Kn);fi=ev(f,site);g1=ev(mu([0]+Kn),site);g2=ev(mu(f),site)
    p0=(e+h*b)%p;p1=(-2*h*(a+1))%p
    Rfx=[hull2(a,b),hull2(1,b),hull2(1,a)]
    A=[mu([0]*j+Qt)for j in range(3)]
    Act=[(sm([0]+A),-sm(A))for A in A]
    def sample(T):
        b0=(q2-q1*T)%p;ell=(q0*T-q1)%p;c=(q3-q2*T)%p
        A0,A1,A2=[ev(F,T)for F in Act]
        m_,v,w=P([ell*A1+b0*A0,ell*A2+c*A0,b0*A2-c*A1])
        J=(w+tau*v-tau*tau*m_)%p
        U=P([(Kn[1]+tau*Kn[2])*w-Kn[0]*(v-tau*m_),Kn[2]*(w+tau*v)+(Kn[0]+tau*Kn[1])*m_])
        E=scale(sub(mul(C,U),scale(Qt,2*H*J)),ibeta)
        N=(E[2]*b0*b0-E[1]*b0*ell+E[0]*ell*ell)%p
        L0=P([-q1,-q2,-q3]);L1=P([q0,q1,q2])
        F=det([L0,L1,[A0,A1,A2]])
        Pg=(h*b0*b0-p1*b0*ell+p0*ell*ell)%p
        basic={"Pg":Pg,"kappa":Kn[2],"F":F,"m":m_,"q0":q0,"C1":C[1],"HH":q0*q2-q1*q1,
               "L":ell,"E2":E[2],"Omega":b0*b0+ell*c,"J":J,"Bt":b0+tau*ell,
               "dstar":c-tau*b0,"Ug^h":U[0]*ell-U[1]*b0,"Cg":C[0]*ell-C[1]*b0}
        basic={k:v%p for k,v in basic.items()}
        if head_only:
            return basic
        Y=(E[2]*b0-ell*E[1])%p;th=(ell*E[2])%p
        Bh=(b0*th+ell*Y)%p;Zh=(c*th-b0*Y)%p
        Uh=(U[0]*Bh+U[1]*Zh)%p
        # Equivalent polynomial B_flat normalization; all its denominators
        # below are sampled old units, not a T projection assumption.
        Bf=(c*E[2]+b0*E[1]-ell*E[0])*beta*inv(cs)%p
        Y2=Y*Y%p;t2=th*th%p
        Ph=(p0*t2+p1*th*Y+h*Y2)%p
        L=(p1*th*Bh+h*(Y*Bh+th*Zh))%p
        X=(th*L*Uh-Bf*(t2*(4*e*Y*Bh+th*p0*Bh-3*th*(e+h)*Zh)
                          +(th*Zh-(Y+2*th)*Bh)*Ph))%p
        RT=P([r0+T*r1+T*T*r2 for r0,r1,r2 in zip(*Rbasis)])
        RR=ev(RT,site)
        FR=add(scale(Rfx[0],S*e*ev(RT,1)),scale(Rfx[1],2*e*ev(RT,a)),scale(Rfx[2],-Do*ev(RT,b)))
        UR=quo(sub(mul(Kn,FR),scale(RT,2*Do*Fn)),Q)
        BR=scale(sub(mul(C,UR),scale(FR,2*H)),inv((a-1)**2*S*Do))
        Bhr=(BR[0]*t2+BR[1]*th*Y+BR[2]*Y2)%p
        A1=(Bhr*(th*g1-Y*fi)-th*H*Ph*RR)%p
        A2=(Bhr*g2-H*(4*e*t2-Ph)*RR)%p
        I=(Bf*A1+Uh*A2)%p
        return N,X,I,basic
    return sample
def feasible_a(a):
  return all(x%p for x in (a-1,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17))

def role(t,m,RB):
    ids=[i for i in range(3)if i!=t]
    mold=(9,7,10)[t];ucap=(2,1,1)[t];fcap=4+ucap;ncap=mold+4
    early_cap=32*mold+152
    third_caps=[26*mold+152+16*(i!=0)for i in ids]
    xs=[a for a in range(p)if feasible_a(a)][:early_cap+1]
    assert len(xs)==early_cap+1
    # Two input terminal pads and exact interpolation cap in a.
    graph={"Mbase":("F",1,"m",2,10+3*ucap),"Lghost":("L",1,"E2",2,mold+4),
           "Oghost":("Omega",2,"J",2,16+2*(t!=0)),"Ltau":("Bt",1,"dstar",1,4+2*(t!=0)),
           "LD":("L",1,"DER",3,ncap+6)}
    single={"F1":("F",1,fcap),"F0":("F",0,fcap),"ND_T":("F",0,ncap+3*fcap),"ND_S":("F",0,ncap+3*fcap),
            "Bt1":("Bt",1,2+(t!=0)),"Omega2":("Omega",2,4),
            "q0":("q0",0,2),"HH":("HH",0,4)}
    if t==2:
        graph["e_JPg"]=("J",2,"Pg",2,24)
        single.update({"e_J2":("J",2,5),"e_Pg2":("Pg",2,7),"kappa":("kappa",0,3),
                       "e_DJ":("J",2,10),"e_DPg":("Pg",2,14)})
    val={k:[]for k in (*graph,*single)}
    EV=[];IV=[[],[]]
    for j,a in enumerate(xs):
        F=make_frame(a,m,RB,t,ids[0])
        row=[F(T)for T in range(17)]
        polyN=itp(range(5),[v[0]for v in row[:5]])
        X,I=(itp(range(cap+1),[v[k]for v in row[:cap+1]])for k,cap in ((1,16),(2,14)))
        assert (ev(polyN,17),ev(X,17),ev(I,17))==F(17)[:3]
        G=make_frame(a,m,RB,t,ids[1])
        right=itp(range(15),[G(T)[2]for T in range(15)])
        assert (ev(polyN,17),ev(X,17),ev(right,17))==G(17)[:3]
        EV.append(syl(polyN,X));IV[0].append(syl(polyN,I));IV[1].append(syl(polyN,right))
        def one(n,s):
            if s=="DER":return diff(polyN)
            return itp(range(n+1),[g[3][s]for g in row[:n+1]])
        for key,(s0,d0,s1,d1,cap)in graph.items():
            if j<=cap:val[key].append(syl(one(d0,s0),one(d1,s1)))
        for key,(s,dT,cap)in single.items():
            if j>cap:continue
            if key in ("ND_T","ND_S"):
                F0,F1=one(1,"F");z0,z1=-F0%p,F1
                if key=="ND_T":
                    W=sum(k*polyN[k]*pow(z0,k-1,p)*pow(z1,4-k,p)for k in range(1,5))%p
                else:
                    W=sum((4-k)*polyN[k]*pow(z0,k,p)*pow(z1,3-k,p)for k in range(4))%p
                val[key].append(W)
            elif key in ("e_DJ","e_DPg"):
                r0,r1,r2=one(2,s)
                val[key].append((r1*r1-4*r0*r2)%p)
            else:val[key].append(one(dT,s)[-1])
    av=symbols("a")
    poly=lambda A:Poly.from_list(A[::-1],av,modulus=p)
    AA={k:poly(itp(xs[:len(v)],v))for k,v in val.items()}
    H=Poly((av-3)*(av-2)**2*(av-1)**3,av,modulus=p);Jm=AA["HH"]
    K=AA["Mbase"].exquo(Jm);L=AA["Lghost"];O=AA["Oghost"].exquo(AA["Ltau"])
    assert tuple(A.degree()for A in (H,Jm,K,L,O,AA["Ltau"]))==(6,4,6+3*ucap,mold+4,12,4+2*(t!=0))
    P0=(H,Jm,K,L,O)
    chart_poles=Poly((av**3-7*av**2+10*av-2)*(av*av-4*av+2)*(3*av-5),av,modulus=p)
    e=Poly(4*av**3-24*av**2+39*av-17,av,modulus=p)
    assert all(A.gcd(chart_poles*e).degree()==0 for A in P0)
    assert all(A.gcd(B).degree()==0 for i,A in enumerate(P0)for B in P0[i+1:])
    assert all(A.gcd(A.diff()).degree()==0 for A in (*P0[1:],AA["Ltau"]))
    tlist=((Jm,"q0"),(L,"q0"),(L,"LD"),(O,"Omega2"),(O,"Ltau"),
           (AA["Ltau"],"Bt1"),(AA["Ltau"],"HH"))
    assert all(A.gcd(AA[tag]).degree()==0 for A,tag in tlist)
    assert K.gcd(AA["F0"]).gcd(AA["F1"]).degree()==0
    assert K.gcd(AA["ND_T"]).gcd(AA["ND_S"]).degree()==0
    if t==2:
        assert e.gcd(e.diff()).degree()==0 and e.gcd(chart_poles).degree()==0
        assert all(e.gcd(AA[tag]).degree()==0
                   for tag in ("e_JPg","e_J2","e_Pg2","e_DJ","e_DPg","kappa"))
    for a in (1,2,3):
        F=make_frame(a,m,RB,t,ids[0],head_only=True);row=[F(T)for T in range(4)]
        U=itp(range(4),[r["Ug^h"]for r in row])
        C=itp(range(2),[r["Cg"]for r in row[:2]])
        assert U[-1] and syl(U,diff(U)) and syl(U,C) and row[0]["C1"]

    A=poly(itp(xs,EV))
    expected=(H**3*Jm**6*K**4*L**6*O*(e**10 if t==2 else 1)).monic()
    counts=[]
    for cap,vals in zip(third_caps,IV):
        B=poly(itp(xs[:cap+1],vals[:cap+1]))
        assert (A.degree(),B.degree())==(early_cap,cap)
        assert all(int(B.eval(v))%p==y for v,y in zip(xs[cap+1:],vals[cap+1:]))
        G=A.gcd(B)
        assert G==expected
        counts.append(G.degree())
    assert tuple(counts)==[(180,180),(156,156),(204,204)][t]
    print("N_B=0 tau",t,"old early/third degrees",early_cap,third_caps,
          "gcd degrees",counts,"and all complex/projective units",flush=True)

def main(args=(),field=None):
    assert args in ((),("0",),("1",),("2",))
    if field is None:
        field=run_path(str(Path(__file__).resolve().with_name("sdirk16-sealed-head-field-check.py")))
    field["main"]()
    m,RB=scalar_head()
    for t in (range(3)if not args else (int(args[0]),)):
        role(t,m,RB)

if __name__=="__main__":
    from sys import argv
    main(tuple(argv[1:]))
