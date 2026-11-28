"""Exact s-degree 68 and true guarded s-degree 24 at a literal early Gauss contact."""
from gauss_probe import *
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx
from math import lcm

QF=fmpq_mpoly_ctx.get(('w','v','u','s','z'),ordering='lex')
O,V,U,S,Z=QF.gens()
Qa=O**4-140*O**3+90*70*O**2-20*70**2*O+70**3
Qb=V*V-2;Qc=U**3-4*U*U-U+2
delR=lambda F:((F%Qa)%Qb)%Qc

XI=fmpz_mpoly_ctx.get(('w','v','u','s'),ordering='lex')
Xi,Yi,Ui,Si=XI.gens()
QaI=XI.from_dict({e[:4]:int(a.numerator) for e,a in Qa.to_dict().items()})
QbI=Yi*Yi-2;QcI=Ui**3-4*Ui*Ui-Ui+2

def prange(x,n):
    C=[QF.constant(1)]
    for j in range(n):C.append(delR(C[-1]*x))
    return C
def qc(F,i,k):
    return QF.from_dict({e[:i]+(0,)+e[i+1:]:q for e,q in F.to_dict().items() if e[i]==k})
def divm(F,H,i):
    d=H.degrees()[i]
    assert qc(H,i,d)==1
    ans=QF.constant(0)
    while F and F.degrees()[i]>=d:
        n=F.degrees()[i]-d
        a=qc(F,i,n+d)*QF.gens()[i]**n
        ans+=a;F=delR(F-a*H)
    return ans,F

def izc(A,n):
    Q={e:v for e,v in A.to_dict().items()}
    den=lcm(*(int(v.denominator) for v in Q.values()))
    F=[{} for _ in range(n+1)]
    for (o,v,u,s,i),a in Q.items():
        x=a*den; assert x.denominator==1
        F[i][o,v,u,s]=int(x.numerator)
    return [XI.from_dict(f) for f in F],den

def resdet(A,B):
    m,n=len(A)-1,len(B)-1
    rows=[]
    for F,num in ((A,n),(B,m)):
        for i in range(num):rows.append({i+j:a for j,a in enumerate(reversed(F)) if a})
    X0=XI.constant(0);cur={0:XI.constant(1)}
    for row in rows:
        nx={}
        for mask,v in cur.items():
            for j,a in row.items():
                q=1<<j
                if mask&q:continue
                c=(((v*a)%QaI)%QbI)%QcI
                if (mask>>(j+1)).bit_count()&1:c=-c
                nx[mask|q]=nx.get(mask|q,X0)+c
        cur={k:v for k,v in nx.items() if v}
    assert len(cur)==1
    return next(iter(cur.values()))

@lru_cache(None)
def original(side):
    raw=fourth_row('star')
    D0=mat_minor(raw[0],raw[1],raw[2]);D1=mat_minor(raw[0],raw[1],raw[3])
    aa,bb=2+V,2-V
    om=O/70
    g0=delR(om*((bb if side==0 else aa)/2))
    inv_om=20-90*om+140*om**2-70*om**3
    gi=delR(inv_om*(aa if side==0 else bb))
    assert delR(g0*gi)==1
    gp=prange(g0,30)
    lhs=prange(V/2,1)
    us=prange(U,2)
    def put(F):
        out=QF.constant(0)
        for (i,j,k,l,m),a in F.to_dict().items():
            out+=a*delR(lhs[i]*us[j]*gp[k])*S**m*Z**l
        return delR(out)
    a,b=aa,bb
    c,x=gi-1-U,gi-1
    F0=(S-a)**2*(S-b)**2*(S-c)*(S-x)
    F1=(S-a)*(S-b)*(S-x)
    A,R=divm(put(D0),delR(F0),3); assert not R and delR(A*F0)==put(D0)
    B,R=divm(put(D1),delR(F1),3); assert not R and delR(B*F1)==put(D1)
    assert A.degrees()[3:]==(17,3) and B.degrees()[3:]==(20,4)
    nd=lambda X,i:max(e[3] for e in X.to_dict() if e[4]==i)
    assert [nd(A,i) for i in range(4)]==[17,12,7,2]
    assert [nd(B,i) for i in range(5)]==[20,15,10,5,0]
    ia,da=izc(A,3);ib,db=izc(B,4)
    Γ=resdet(ia,ib)
    assert Γ.degrees()[3]==68
    Gamma=QF.from_dict({(*e,0):int(a) for e,a in Γ.to_dict().items()})
    bad=delR((S*S-4*S+2)**12*(S**3-9*S*S+18*S-6)**6*(S-c)*(S-x))
    R0,rem=divm(Gamma,bad,3)
    assert not rem and delR(R0*bad)==Gamma and R0.degrees()[3]==24
    print('actual early Gauss contact',side,'exact complete s degrees',Gamma.degrees()[3],R0.degrees()[3],flush=True)
    return Gamma,R0,(da,db)

if __name__=='__main__':
    for i in (0,1):original(i)
