"""Complete exact ratio projections, then full guarded local gamma/ratio fibers."""
from symmetric_head import *
from residue_tools import mod
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz
from collections import defaultdict

def zres(F,G):
    return red(F.resultant(G,3))
def local_un(F,p,u0):
    j=F.degrees()[2]
    L=[0]*(j+1)
    for (a,b,i,r,s),v in F.to_dict().items():
        assert a==r==s==0
        L[i]=(L[i]+mod(v,p)*pow(u0,b,p))%p
    return nmod_poly(L,p)

def fz(F,p,u0,Gamma,P):
    K=Gamma.context();N=F.degrees()[3]
    if N<0:return P(0)
    L=[K(0)]*(N+1)
    for (a,b,i,r,s),v in F.to_dict().items():
        assert a==s==0
        L[r]+=K(mod(v,p)*pow(u0,b,p)%p)*Gamma**i
    return P(L)

PIVOTS=((0,1,2),(1,2,3),(1,2,4),(0,1,3),(0,1,4))
def outer(F,guards,names):
    out=[]
    for j in PIVOTS[1:]:
        A=zres(F[PIVOTS[0]],F[j])
        print('exact projection raw',j,A.degrees()[2],flush=True)
        B,ee=defl(A,guards)
        print('exact projection',j,A.degrees()[2],B.degrees()[2],dict((n,e) for n,e in zip(names,ee) if e),flush=True)
        out.append((j,A,B))
    return out

def replay(ps=(),cut=True):
    now=monotonic()
    F,deps=polynomial_modes()
    R,guards,names,*_=build()
    outs=outer(F,guards,names)
    urel=fmpq_poly([2,-1,-4,1])
    assert urel.factor()[1]==[(urel,1)]
    for p in ps:
        if not fmpz(p).is_prime():continue
        for v,vdeg in nmod_poly([2,-1,-4,1],p).roots():
            if vdeg!=1:continue
            u0=int(v); gg=[];ds=[]
            try:
                for j,A,B in outs:
                    aa,bb=local_un(A,p,u0),local_un(B,p,u0)
                    ds.append((aa.degree(),bb.degree()))
                    if not (aa.degree()==A.degrees()[2] and bb.degree()==B.degrees()[2]):break
                    gg.append(bb)
            except ZeroDivisionError:continue
            if len(gg)!=len(outs):continue
            G=gg[0]
            ggd=[G.degree()]
            for B in gg[1:]:
                G=G.gcd(B);ggd.append(G.degree())
            print('place',p,u0,'full projections',ds,'successive gcd',ggd,flush=True)
            if not cut:continue
            if G==1:
                print('complete diagonal exclusion',p,u0,'elapsed',monotonic()-now,flush=True)
                return
            report=[]
            for gp,ex in G.factor()[1]:
                K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,gp.coeffs()))),var='G');P=fq_default_poly_ctx(K);Ga=K.gen()
                ff={i:fz(v,p,u0,Ga,P) for i,v in F.items()}
                if not any(V.degree()==F[i].degrees()[3] for i,V in ff.items()):
                    report.append((gp.degree(),ex,'no leading ratio'));continue
                U=P(0)
                for V in ff.values():U=U.gcd(V)
                if U==1:
                    report.append((gp.degree(),ex,'empty'));continue
                guard_truth=[n for v,n in zip(guards,names) if fz(v,p,u0,Ga,P)[0]==0]
                report.append((gp.degree(),ex,U.degree(),guard_truth))
            print('local ratio fibers',report,flush=True)
            if all(w[-1]=='empty' for w in report):
                print('complete gamma and ratio exclusion',p,u0,'elapsed',monotonic()-now,flush=True)
                return
    if cut:assert False,'no complete place'
if __name__=='__main__':
    import sys
    replay(tuple(map(int,sys.argv[1:])) or (193,977,1009,1031,1103,2753))
