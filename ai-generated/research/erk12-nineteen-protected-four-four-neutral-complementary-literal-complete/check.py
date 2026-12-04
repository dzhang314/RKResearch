"""Five fixed honest nodes; characteristic-zero replay, no numerical tableau sampled."""
import sys
from pathlib import Path
from itertools import permutations, combinations
from functools import reduce
from math import prod
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
 "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import K, roots, orbits, monic, J, ev, clear, sp, Q, en, sat, rem, ZERO as MZERO, T as MT
from flint import fmpq_poly
from polynomial import P0, T, det3, degdrop

def bary(i,inds,s):
    return 1/prod((s[i]-s[j] for j in inds if j!=i),start=K(1)) if i in inds else K(0)

def primitive(f):
    return [K(0)]+[x/(i+1) for i,x in enumerate(f)]

def geometry(pi):
    v=[roots[k] for k in pi];s=[1-x for x in v];nd=[K(0),*roots,K(1)]
    F=monic(nd[:-1]);G=[J(F,x) for x in v];a,b=v[:2]
    ls=[]
    for x in v:
        f=monic(k for k in nd if k!=x);ls.append([u/ev(f,x) for u in f])
    beta=[J(f,K(1)) for f in ls]
    N=[[J(f,x)-G[j]*J(f,a)/G[0] for f in ls] for j,x in enumerate(v)]
    B=[[beta[j]*n/beta[i] for i,n in enumerate(row)] for j,row in enumerate(N)]
    E=[[beta[j]*(J(f,x)-G[j]*(J(f,a)*(x-b)/(G[0]*(a-b))+J(f,b)*(x-a)/(G[1]*(b-a))))/beta[i]
        for i,f in enumerate(ls)] for j,x in enumerate(v)]
    return v,s,G,beta,N,B,E

def primitives(v,p):
    D=monic([K(0),K(0),v[p],v[p]]);out=[]
    for _ in range(3):
        D=primitive(D);out.append([ev(D,x) for x in v])
    return out

def cof(H,p,q):
    v,s,G,beta,N,B,E=H;psi,psi2,_=primitives(v,p);out=[K(0)]*5
    for omit in range(5):
        if omit==q: continue
        i,j,k=[i for i in range(5) if i not in (omit,q)]
        d=det3([[psi[i],psi[j],psi[k]],[s[i]*psi[i],s[j]*psi[j],s[k]*psi[k]],[psi2[i],psi2[j],psi2[k]]])
        vd=(s[j]-s[i])*(s[k]-s[i])*(s[k]-s[j])
        out[omit]=d*vd*prod(beta[t]*(s[t]-s[q]) for t in (i,j,k))
    return out

def aspoly(f):
    cc=[{} for _ in range(f.degrees()[0]+1)]
    for (i,j,k),v in f.terms():
        assert j==0;cc[i][k]=v
    return P0([K(fmpq_poly([r.get(i,0) for i in range(max(r)+1)])) if r else K(0) for r in cc])

def mdet(z):
    if len(z)==1:return z[0][0]
    return sum(((-1)**i*rem(a*mdet([r[:i]+r[i+1:] for r in z[1:]]))
                for i,a in enumerate(z[0]) if a),MZERO)

def eigentail(H):
    # Rebuild the earlier full honest-suffix pencil and grade-seven selector.
    clear();v,s,G,beta,N,B,E=H;y,x=s[-2:]
    Z=[bary(i,range(5),s) for i in range(5)]
    u=[bary(i,range(1,5),s) for i in range(5)]
    mat=[[sp(B[j][i]*Z[i])-(MT*sp(u[j]) if i==j else 0) for i in range(5)] for j in range(1,5)]
    ds=[(-1)**i*mdet([r[:i]+r[i+1:] for r in mat]) for i in range(5)]
    cp=[aspoly(d) for d in ds];assert reduce(P0.gcd,cp).degree()==0
    g=[Q(-2/(x*x))*Q(f)/Q(ds[4]) for f in ds]
    for d in ds:en(d)
    tau=(g[3]*Q(y*y*(y/x-K(3)/2))-1)/Q(y-x)
    h=[Q(1)+tau*Q(v-x) for v in s]
    W=[Q(0),Q(0)]+[sum(g[i]*Q(E[j][i]*u[i]) for i in range(5))/g[j] for j in range(2,5)]
    f=aspoly(sat(sum(a*b for a,b in zip(h,W)).n))
    assert f.degree()==6
    return f,cp

def kd(z):
    if len(z)==1:return z[0][0]
    return sum(((-1)**i*a*kd([r[:i]+r[i+1:] for r in z[1:]]) for i,a in enumerate(z[0])),K(0))

def early_exterior(H,rho):
    # The pinned placement-independent equations have already proved reflection 0.
    v,s,G,beta,N,B,E=H;d=[bary(i,range(1,5),s) for i in range(5)]
    e=[bary(i,(0,2,3,4),s) for i in range(5)]
    mat=[[B[j][i]*d[i]-(rho*s[j]*d[j] if i==j else 0) for i in range(1,5)] for j in range(1,5)]
    assert not kd(mat)
    # Drop the first equation in the four-component pencil and check the cofactors.
    g=[None]+[(-1)**i*kd([r[:i]+r[i+1:] for r in mat[1:]]) for i in range(4)]
    assert all(g[1:])
    aa=sum(B[j][0]*e[0]/g[j] for j in range(1,5))
    bb=sum(sum(B[j][i]*e[i]*g[i] for i in range(1,5))/g[j] for j in range(1,5))
    assert aa;g[0]=-bb/aa;assert g[0]
    return [x*w for x,w in zip(s,g)] # beta/S up to common scale

def two_early_exteriors(H,p,q):
    v,s,G,beta,N,B,E=H;psi,psi2,_=primitives(v,p);D=[i for i in range(5) if i!=q]
    def equations(V):
        mat=[[sum((V[i]*obs[i]*s[i]**k for i in D),P0(0)) for k in range(3)]
             for obs in (psi,[x*y for x,y in zip(s,psi)],psi2)]
        F=mat[2];return det3(mat),F[0]*F[2]-F[1]**2
    if q==0:
        H0={i:P0(bary(i,D,s)/N[i][q]) for i in D}
        f,g=equations(H0);assert f or g # constant affine numerator
        V={i:(P0(s[i])-T)*x for i,x in H0.items()}
        guards=[P0([-s[i],1]) for i in D]
    else:
        DD=[i for i in D if i!=0];V={i:P0(bary(i,DD,s)/N[i][q]) for i in DD}
        V[0]=T;guards=[T]
    a,b=equations(V);d=degdrop(a.gcd(b),guards)
    assert d.degree()==0

def first_eleven(H,p):
    v,s,G,beta,N,B,E=H;_,psi2,psi3=primitives(v,p);D=list(range(1,5))
    phi=[(x-v[0])*psi2[i]-psi3[i]+psi3[0]*G[i]/G[0] for i,x in enumerate(v)]
    assert all(phi[i] for i in D)
    def equations(h):
        # u_i=phi_i/h_i. Clear product of the four nonzero h_i.
        R=[P0(0)]+[h[j]*sum((N[j][i]*phi[i]*prod((h[k] for k in D if k!=i),start=P0(1))
              for i in D),P0(0))/phi[j] for j in D]
        return [(s[2]-s[1])*(R[k]-R[1])-(s[k]-s[1])*(R[2]-R[1]) for k in (3,4)]
    f,g=equations([P0(1)]*5);assert f or g
    a,b=equations([P0(x)-T for x in s])
    h=degdrop(a.gcd(b),[P0([-s[i],1]) for i in D])
    assert h.degree()==0

def run(pi):
    H=geometry(pi);f,cp=eigentail(H);cs=[early_exterior(H,K(1)/m) for m in (5,2)]
    totals=[0]*4
    for p,q in permutations(range(5),2):
        c=cof(H,p,q);h=sum((a*b for a,b in zip(cp,c)),P0(0))
        assert f.gcd(h).degree()==0;totals[0]+=1
        for g in cs:
            assert sum(a*b for a,b in zip(c,g));totals[1]+=1
        two_early_exteriors(H,p,q);totals[2]+=1
        if q==0:first_eleven(H,p);totals[3]+=1
    assert totals==[20,40,20,4]
    print('PASS',''.join(map(str,pi)),'checks:',*totals,flush=True)
if __name__=='__main__':
    for pi in orbits():run(pi)
