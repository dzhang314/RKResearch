"""Exact finite residue replay of the genuinely paid forward/reverse cubic mark.

The default tuple is the earlier formal Hensel witness for the original
affine/hull equations, not a tableau. Its two Radau orientations are
kept separate. All arithmetic is exact in the finite Radau splitting
field chosen from its fixed polynomial.
"""
from flint import nmod_poly, fmpz_mod_poly, fmpz_mod_poly_ctx
from pathlib import Path
from fractions import Fraction
from math import isqrt,prod
import argparse, json
from itertools import permutations
from functools import cache
P=argparse.ArgumentParser()
P.add_argument('--tuple',nargs=6,type=int,default=[331,209,53,289,322,134])
P.add_argument('--output')
P.add_argument('--ring-data', type=Path, help='Replay supplied scalar residues over a prime power')
P.add_argument('--select', nargs=6, type=int, metavar=('J','K','L','ETA','X','TAU'),
               help='Replay just one old-clock order, eta, Radau root x, and third ghost tau')
A0=P.parse_args(); A=A0
ring = json.loads(A.ring_data.read_text()) if A.ring_data is not None else None
assert ring is None or A.select is None
prime,z0,a0,p0,r0,s0=(A.tuple if ring is None else
                      [ring[k] for k in ('prime','z','a','p0','r','s')])
m0 = prime if ring is None else ring['modulus']
if ring is not None: assert m0==prime**ring['exponent']
assert prime>11 and all(prime%d for d in range(2,1+isqrt(prime)))
if ring is None:
    ab=lambda v:nmod_poly(v,prime)
    facs=ab([3,-12,10]).factor()[1]
    assert sum(q.degree()*m for q,m in facs)==2 and all(m==1 for q,m in facs)
else:
    ab=fmpz_mod_poly_ctx(m0)
    facs=[(ab([-ring['x'],1]),1)]
def run(mod):
    class B:
        def __init__(self,t):
            if isinstance(t,B):self.n=t.n
            elif isinstance(t,(nmod_poly,fmpz_mod_poly)):self.n=t%mod
            else:
                n=Fraction(t)
                self.n=ab([n.numerator*pow(n.denominator,-1,m0)%m0])
        def __add__(self,t):
            if isinstance(t,P0):return NotImplemented
            return B(self.n+B(t).n)
        __radd__=__add__
        def __neg__(self):return B(-self.n)
        def __sub__(self,t):
            if isinstance(t,P0):return NotImplemented
            return self+-B(t)
        def __rsub__(self,t):return B(t)+-self
        def __mul__(self,t):
            if isinstance(t,P0):return NotImplemented
            return B(self.n*B(t).n)
        __rmul__=__mul__
        def __pow__(self,k):return B(self.n.pow_mod(k,mod))
        def inv(self):
            if ring is not None:
                return B(pow(int(self.n[0]),-1,m0))
            h,j,k=self.n.xgcd(mod)
            if h!=1:raise ValueError('nonunit scalar')
            x=B(j); assert x*self==1
            return x
        def __truediv__(self,t):return self*B(t).inv()
        def __rtruediv__(self,t):return B(t)*self.inv()
        def __eq__(self,t):return self.n==B(t).n
        def __str__(self):return str(self.n)
    class P0:
        def __init__(self,L):
            self.l=[B(t) for t in L]
            while self.l and self.l[-1]==0:self.l.pop()
        @staticmethod
        def c(x):return x if isinstance(x,P0) else P0([x])
        def __getitem__(self,i):return self.l[i] if i<len(self.l) else B(0)
        def deg(self):return len(self.l)-1
        def __eq__(self,a):return self.l==P0.c(a).l
        def __add__(self,t):
            t=P0.c(t);return P0([self[i]+t[i] for i in range(max(len(self.l),len(t.l)))])
        __radd__=__add__
        def __neg__(self):return P0([-t for t in self.l])
        def __sub__(self,t):return self+-P0.c(t)
        def __rsub__(self,t):return P0.c(t)+-self
        def __mul__(self,t):
            t=P0.c(t);a=[B(0)]*(len(self.l)+len(t.l)-1)
            for i,v in enumerate(self.l):
                for j,w in enumerate(t.l):a[i+j]+=v*w
            return P0(a)
        __rmul__=__mul__
        def __pow__(self,k):
            out=P0([1]);x=self
            while k:
                if k&1:out*=x
                k//=2
                if k:x*=x
            return out
        def __truediv__(self,t):return self*B(t).inv()
        def divmod(self,t):
            d=t.deg()
            assert d>=0
            if self.deg()<d:return P0([]),self
            u=self.l[:];z=[B(0)]*(len(u)-d);s=t[d].inv()
            for k in range(len(u)-1,d-1,-1):
                c=u[k]*s;z[k-d]=c
                for j,w in enumerate(t.l):u[k-d+j]-=w*c
            return P0(z),P0(u)
        def __mod__(self,t):return self.divmod(t)[1]
        def exactdiv(self,t):
            x,r=self.divmod(t);assert r==0
            return x
        def inv_mod(self,t):
            a,b=t,self; x,y=P0([]),P0([1])
            while b!=0:
                q,r=a.divmod(b)
                a,b=b,r;x,y=y,x-q*y
            if a.deg()!=0:raise ValueError('nonunit polynomial')
            ans=(x/a[0])%t;assert (self*ans)%t==1
            return ans
        def integ(self,k=1):
            return P0([0]*k+[v/prod(i+j for j in range(1,k+1)) for i,v in enumerate(self.l)])
        def at(self,a):
            o=P0([]) if isinstance(a,P0) else B(0)
            for h in reversed(self.l):o=o*a+h
            return o
    def det(M):
        if len(M)==1:return M[0][0]
        return sum((-1)**i*M[0][i]*det([[v for j,v in enumerate(row) if j!=i] for row in M[1:]]) for i in range(len(M)))
    X=P0([0,1])
    z,a,p,r,s=map(B,[z0,a0,p0,r0,s0]); o=z.inv()
    j4=P0([1,-14,56,-84,42]);j5=(2*X-1)*P0([1,-18,84,-132,66])
    HH=(j5.at(X*z)*j4.at(z)-j4.at(X*z)*j5.at(z)).exactdiv(X-1)
    HH=HH/HH[4]
    S=HH.exactdiv(X-a); d=p+6
    assert p**3+(S[1]-3*S[2]-S[0])*p**2/2+(6*S[1]-9*S[0])*p/2-9*S[0]==0
    pol=X*(X*X+X*p+p*p/d); R=X*S
    T4=(X-1)*S; hc=X*j4.at(X*z); IP=pol.integ(); II=pol.integ(2); M=(X*X*pol).integ()
    IR=R.integ(); J=(X*R).integ(); delta=IR-J
    H=12*(p*p*(S[2]-p)-d*S[0]); lam=p**3/H
    ell=B(Fraction(1,4))-lam;mu=p*d*S[0]/H
    Bp=X*ell-mu;Cp=(((8*p+6)*X-2*p)*Bp-p*X*(X-1))/(10*(2*p+3))
    assert (Cp*(Bp+X-1)-(X-1)*Bp*Bp).at(r)==0
    kap=lam/Bp.at(B(1)); Pg=pol+S*kap
    PgI=Pg.inv_mod(T4)
    A3=hc*PgI%T4; K0=-IR*PgI%T4; O=-J*PgI%T4; Tf=M*PgI%T4
    assert K0.deg()<=2
    ep=(O-K0).at(r)/A3.at(r)
    nu=((Tf-Bp).at(r)-(r*r-1)*Cp.at(r)/Bp.at(r))/A3.at(r)
    G=O-K0-A3*ep; L=Tf-A3*nu
    assert G.at(s)==0 and G.at(r)==0 and s!=r
    t=-G[2]/G[3]-r-s
    assert G.at(t)==0
    if A0.select is not None: assert t==B(A0.select[5])
    if ring is not None: assert t==B(ring["tau"])
    q0=ab([0,1])%mod
    x=B(q0);y=B(Fraction(6,5))-x
    assert 10*x*y==3 and x!=y
    if ring is not None: assert x==B(ring["x"]) and y==B(ring["y"])
    ca=1-z*a
    Xx=(1-ca*x)/z;Xy=(1-ca*y)/z
    gs=[r,s,t,Xx,Xy]
    assert all(g1!=g2 for j,g1 in enumerate(gs) for g2 in gs[:j])
    assert t!=0 and t!=o and HH.at(t)!=0 and t!=1
    assert all(v!=0 for v in [T4.at(a), ca, G.at(a), G.at(Xx), x, x-y])
    ga=(delta.at(a)-ep*hc.at(a))/G.at(a)
    Nxa=ca/z*(B(Fraction(1,3))-y/2)/(x*(x-y))
    GX=(a-1)*R.at(a)*Nxa/G.at(Xx)
    # Cardinal weight of the fifth physical pure row; no division by
    # any unknown root's weight and no choice of order of the three old roots.
    wa=(z*(X*(X-o)*T4).integ().at(o))/(a*(a-o)*T4.at(a))
    Ptilde=Pg+((ga-Pg.at(a))/T4.at(a))*T4
    tt=X*(X-o)*(X-r)*(X-s)*(X-Xx)*(X-Xy)
    prod0=Ptilde*tt
    assert prod0.deg()<=10
    GT=-z*prod0.integ().at(o)/(wa*tt.at(t))
    assert GX!=0
    diagx=ca*(1-x)/z
    pT=kap*K0.at(t)*GT
    pA=kap*(IR.at(a)+K0.at(a)*ga)
    pX=kap*(K0.at(Xx)*GX-Nxa*R.at(a))
    aX=Nxa*(ga-pol.at(a)); selfX=diagx*GX
    Y=(X-r)*(X-s)
    def mark(i,gw,pb,pure=False):
        w=B(int(pure))
        k0=Bp.at(i)*gw-w*IP.at(i)
        k1=i*k0-Cp.at(i)*gw+w*II.at(i)
        k2=L.at(i)*gw+w*(nu*hc.at(i)-M.at(i))
        return k2-(r+s)*k1+r*s*k0-Y.at(B(1))*pb
    zt=mark(t,GT,pT)
    za=mark(a,ga,pA,True)
    zx=mark(Xx,GX,pX)-Y.at(a)*aX-Y.at(Xx)*selfX
    def qfun(T):return T*(T-y)*(2*T-y)
    assert (1-x)*qfun(x)==x*x*(x-y)**2/2
    TY=(1-z*t)/ca
    new=z*(zt*qfun(TY)+za*qfun(B(1))+zx*qfun(x))-ca/2*(t-r)*(t-s)*TY*TY*(TY-y)**2*GT
    # Literal modular reconstruction only. All old proper and the two
    # small Radau clocks split in this diagnostic residue field.
    assert mod.degree()==1
    vv=lambda q:int(q.n[0])
    P=m0
    z_,a_,pp,r_,s_,t_,xx,yy,ca_,Xx_,Xy_,o_=map(vv,[z,a,p,r,s,t,x,y,ca,Xx,Xy,o])
    inv=lambda x:pow(int(x)%P,-1,P)
    def val(f,x):return vv(f.at(B(x)))
    old=([k for k in range(P) if val(S,k)==0] if ring is None else ring["old"])
    assert len(old)==3 and all(val(S,k)==0 for k in old)
    assert len({k%prime for k in old})==3
    pure=[0]+old+[1,a_,o_]
    wt={}
    for j in pure:
        f=P0([1])
        for i in pure:
            if i!=j:f*=X-i
        wt[j]=vv(z*f.integ().at(o)/f.at(B(j)))
    assert all(wt[j] for j in pure if j!=o_)
    gfixed={j:wt[j]*val(Pg,j)%P for j in old+[1]}
    gfixed[a_]=wt[a_]*vv(ga)%P
    ghost=[r_,s_,t_,Xx_,Xy_]
    unknown=ghost+[o_]
    Gv={0:0,**gfixed}
    for u in unknown:
        f=P0([1])
        for j in unknown:
            if u!=j:f*=X-j
        Gv[u]=-sum(w*val(f,k) for k,w in gfixed.items())*inv(val(f,u))%P
    assert all(Gv[u] for u in ghost)
    assert Gv[t_]==vv(GT)*wt[a_]%P and Gv[Xx_]==vv(GX)*wt[a_]%P
    Om={}
    for j in ghost:Om[j]=prod(j-k for k in ghost if k!=j)%P
    hy_rel={j:Om[Xy_]*Gv[Xy_]*inv(Om[j]*Gv[j])%P for j in ghost}
    naX=vv(Nxa);naY=vv(ca/z*(B(Fraction(1,3))-x/2)/(y*(y-x)))
    assert (hy_rel[Xx_]*naX+naY)%P==0
    za=ca_*inv(z_)%P
    def solve(nodes,start,ys):
        A=[[pow(t,k,P) for t in nodes]+[rhs%P] for k,rhs in enumerate(ys,start)]
        n=len(nodes);assert len(A)==n
        for j in range(n):
            z=next(i for i in range(j,n) if A[i][j])
            A[z],A[j]=A[j],A[z]
            v=inv(A[j][j]);A[j]=[x*v%P for x in A[j]]
            for i in range(n):
                if i!=j:
                    w=A[i][j];A[i]=[(x-w*y)%P for x,y in zip(A[i],A[j])]
        return [a[-1] for a in A]
    def lor(f,X):return sum(w*pow(X,k,P) for k,w in enumerate(f))%P
    def shape_build(order,eta,verbose=False):
        j,k,l=order; dclock=(1-ca_*eta)*inv(z_)%P
        Xs=[0,j,k,l,1,r_,s_,t_,a_,Xx_,Xy_,dclock,o_]
        wb=[wt[v] if i in (0,1,2,3,4,8,12) else 0 for i,v in enumerate(Xs)]
        gg=[Gv[v] if i!=11 else 0 for i,v in enumerate(Xs)]
        vv0=[(gg[i]-wb[i]*val(pol,x))%P for i,x in enumerate(Xs)]
        assert all(vv0[i]==0 for i in [0,1,2,3,11])
        assert all(vv0[i]==gg[i] for i in [5,6,7,9,10])
        H=lambda m,u:wb[m]*pow(Xs[m],u+1,P)*inv(u+1)%P
        N=[[0]*13 for _ in range(13)]
        N[1][1]=j*inv(2)%P
        alpha=pow(j,3,P)*inv(6*val(pol,j))%P
        def linear_source(row,indices,r0,r1,r2=None,r3=None):
            terms=[r0,r1,r2,r3][:len(indices)]
            assert all(x is not None for x in terms)
            ts=solve([Xs[c] for c in indices],1,terms)
            for c,z in zip(indices,ts):N[row][c]=z*inv(wb[c])%P
        linear_source(2,[1,2],H(2,1),H(2,2)+alpha*gg[2])
        def wm(row,k):return sum(N[row][c]*wb[c]*pow(Xs[c],k,P) for c in range(13))%P
        z3j=(wm(1,3)-H(1,3))*inv(gg[1])%P
        z3k=(wm(2,3)-H(2,3))*inv(gg[2])%P
        gg31=(z3k-z3j)*inv(k-j)%P;gg30=(z3j-j*gg31)%P
        ph=[gg30,gg31];phi=lambda x:lor(ph,x)
        linear_source(3,[1,2,3],H(3,1),H(3,2)+alpha*gg[3],H(3,3)+phi(l)*gg[3])
        # Interpolate true degree-two weighted fourth error from its three old samples.
        ps=solve([1,2,3],0,[0,0,0]) if False else None
        def interp(nn,ff):
            u=P0([])
            for idx,z in enumerate(nn):
                f=P0([1])
                for j in nn:
                    if z!=j:f*=X-j
                u+=f*(B(ff[idx])/f.at(B(z)))
            return lambda s:val(u,s)
        psi=interp([j,k,l],[(wm(i,4)-H(i,4))*inv(gg[i])%P for i in [1,2,3]])
        N[9][8]=naX;N[10][8]=naY;N[12][8]=za*inv(9)%P
        for i in range(4,13):
            X0=Xs[i]; own=N[i][8]*wb[8]%P
            rhs=[H(i,1)-own*a_,H(i,2)+alpha*gg[i]-own*a_**2,
                 H(i,3)+phi(X0)*gg[i]-own*a_**3,
                 H(i,4)+psi(X0)*gg[i]-own*a_**4]
            linear_source(i,[1,2,3,4],*rhs)
        if N[4][4]!=0:return None,('fourth diagonal',N[4][4]),(j,k,l)
        # Choose D(1) for the optional terminal row in this literal scout.
        for i in range(13):
            N[i][0]=(wb[i]*Xs[i]-sum(N[i][c]*wb[c] for c in range(1,13)))*inv(wb[0])%P
        # Literal y and second-forward x matrix entries.
        dy=(yy*inv(2)+yy*yy*inv(6*(eta-yy)))%P
        lam=-yy**3*inv(6*eta*(eta-yy))%P
        dx=(1-xx)%P
        ax_y=( (xx*xx*inv(2)-dx*xx)*inv(yy)+hy_rel[Xx_]*yy*yy*inv(6*(eta-yy)) )%P
        N[9][9]=za*dx%P;N[10][9]=za*ax_y%P;N[10][10]=za*dy%P
        for i in range(5,11):
            X0=Xs[i]
            L0=wt[a_]*val(hc,a_)%P if i==8 else 0
            u=val(Bp,X0)*gg[i]-wb[i]*val(IP,X0)
            v=X0*u-val(Cp,X0)*gg[i]+wb[i]*val(II,X0)
            w=val(L,X0)*gg[i]+vv(nu)*L0-wb[i]*val(M,X0)
            rhs=[u,v,w]
            for col in [4,8,9,10]:
                if col<=i:
                    for k0 in range(3):
                        rhs[k0]-=N[i][col]*vv0[col]*pow(Xs[col],k0,P)
            idx=[c for c in [5,6,7] if c<=i]
            ct=solve([Xs[c] for c in idx],0,rhs[:len(idx)])
            if any((sum(z*pow(Xs[c],k0,P) for z,c in zip(ct,idx))-rhs[k0])%P for k0 in range(len(idx),3)):
                return None,('V moment',i),tuple(rhs)
            for c,z in zip(idx,ct):N[i][c]=z*inv(gg[c])%P
        for c in [5,6,7,9,10]:
            N[11][c]=za*hy_rel[Xs[c]]*lam%P
        N[11][11]=za*eta*inv(2)%P
        N[12][11]=N[11][11]
        for c in [5,6,7,9,10]:
            N[12][c]=(o_-Xs[c]-sum(N[i][c] for i in range(12)))%P
        A=[[z_*N[12-j][12-i]%P for j in range(13)] for i in range(13)]
        b=wb[::-1]
        c=[(1-z_*x)%P for x in Xs[::-1]]
        actual=[sum(row)%P for row in A]
        if actual!=c:return None,('abscissa row sums',),tuple((w-v)%P for w,v in zip(actual,c))
        for j in (1,2):
            for i in range(13):
                if j==2 and i==1:continue
                v=sum(A[i][k]*pow(c[k],j,P) for k in range(13))* (j+1)-pow(c[i],j+1,P)
                if v%P:return None,('C(2) or pure cubic row',i,j),v%P
        return (A,b,c),None,None

    # A candidate is only called a tableau if every literal rooted tree
    # through order eleven passes; failure in a residue is not a proof
    # of nonexistence over the characteristic-zero field.
    layers={1:{()}}
    for n in range(2,13):
        layers[n]={tuple(sorted(v+(w,))) for k in range(1,n) for v in layers[n-k] for w in layers[k]}
    def test(A,b,c,cap=11):
        @cache
        def rec(tr):
            j=1;g=1;v=[1]*13
            for u in tr:
                k,fu,a=rec(u);j+=k;g=g*fu%P
                v=[x*sum(m*y for m,y in zip(row,a))%P for x,row in zip(v,A)]
            return j,g*j%P,v
        for j in range(1,cap+1):
            for t in sorted(layers[j]):
                _,f,v=rec(t);delta=(f*sum(x*y for x,y in zip(b,v))-1)%P
                if delta:return j,t,delta
        return None
    results={}
    orders = permutations(sorted(old)) if A0.select is None else [tuple(A0.select[:3])]
    etas = range(1,P) if A0.select is None else [A0.select[3]]
    if ring is not None:
        orders,etas=[tuple(old)],[ring["eta"]]
    for order in orders:
        assert sorted(order)==sorted(old)
        for eta in etas:
            if eta==yy:continue
            t,er,edt=shape_build(order,eta)
            if t is None:
                results[str(er)]=results.get(str(er),0)+1
                if len(results)==1 and results[str(er)]==1:print('first geometry failure',order,eta,er,edt,flush=True)
                continue
            witness=test(*t)
            if witness is None:
                A,b,c=t;next_w=test(A,b,c,12)
                if ring is None:
                    print('FULL EXACT F_P TABLEAU FOUND',P,order,eta,xx,yy,next_w,flush=True)
                else:
                    print(f'FULL ROOTED CHECK at {prime}^{ring["exponent"]}: 3047 conditions',flush=True)
                if A0.output is not None:
                    data={'field':P,'stages':13,'A':A,'b':b,'c':c,'order12_failure':next_w}
                    if ring is not None:
                        data.pop('field')
                        data.update(prime=prime,exponent=ring['exponent'],
                                    characteristic=P,order=11)
                    Path(A0.output).write_text(json.dumps(data)+'\n')
                return True
            tag=str(witness[:2]);results[tag]=results.get(tag,0)+1
            if results[tag]==1:print('first distinct rooted failure',order,eta,witness,flush=True)
    print('scout only: no passing reconstruction for orientation',xx,'paired',yy,'failure counts',results,flush=True)
    return False

found=False
for mod,m in facs:
    if A0.select is not None and (mod.degree()!=1 or ab([-A0.select[4],1]) % mod != 0):
        continue
    if run(mod):found=True;break
print(('literal finite-field scout pass:' if ring is None else
       'literal prime-power replay pass:'),found,flush=True)
if (A0.select is not None or ring is not None) and not found:
    raise SystemExit(1)
