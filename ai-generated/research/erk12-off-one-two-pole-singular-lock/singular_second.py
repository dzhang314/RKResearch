"""Exact simple-place certificate for the singular degree-75 second-clock gate."""
from singular_symbolic import *
from flint import nmod_poly

def strip(pol):
    # Singularity q^2=1/2 is mathematically excluded before this clearing.
    fac=pol.factor()
    vv=[v for v,k in fac[1] if v.degrees()[0]>0]
    assert len(vv)==1
    a=vv[0]
    assert pol==fac[0]*a*(2*q*q-1)**5
    return a

def relation():
    a,b=map(strip,(E,G))
    rr=a.resultant(b,'e')
    rd=rr.to_dict()
    res=fmpz_poly([rd.get((0,i,0),0)for i in range(rr.degrees()[1]+1)])
    factors=res.factor()[1]
    good=[v for v,k in factors if v.degree()==75]
    assert len(good)==1
    return a,b,good[0],factors

def specialise(f,t,p):
    ret=[0]*(f.degrees()[0]+1)
    for (i,j,k),v in f.terms():
        assert k==0
        ret[i]=(ret[i]+int(v)%p*pow(t,j,p))%p
    return nmod_poly(ret,p)

def cl(p,t,ee):
    N=lambda a:nmod_poly(a,p)
    T=N([0,1])
    u=lambda a:pow(int(a)%p,-1,p)
    P0=lambda a,x:int(poly(a,x))%p
    js=[P0(n,ee)*u(s*P0(D,ee))%p for n,s in zip(NUM,DEN,strict=True)]+[1]
    j=N(js)
    k=(2-5*t*t)*u(2*t*t-1)%p
    d=ee*(2*(2*t*t-1)+t*(3*t*t-1))*u(4*(2*t*t-1))%p
    P=N([])
    for i in range(6):
        P+=(sum(comb(m,i)*js[m]*pow(d,m-i,p)for m in range(i,6))*u(i-k))*(T-d)**i
    assert P(1)==0
    assert ((T-d)*P.derivative()-k*P)==j
    gg,iP,re=P.xgcd(j)
    if gg!=1 or j.gcd(j.derivative())!=1:return None
    M=[]
    for z in range(5):
        U=N(js[z+1:])
        V=(-(P*U)%j).integral()
        V-=int(V(1))
        rr=((T-d)*V*iP)%j
        M.append([int(rr[i])for i in range(2,5)])
    QC=[N(list(x))for x in zip(*M,strict=True)]
    g=[]
    for x in QC:
        y,r=divmod(x,T-d)
        assert not r
        g.append(y)
    for i in range(3):
      for h in range(i):
        if g[i].degree()==g[h].degree()==3 and g[i].gcd(g[h])==1:
            return d,k, (h,i), [list(map(int,y.coeffs()))for y in g]
    return None

def proof():
    a,b,f,fs=relation()
    assert f.degree()==75 and a.degrees()==(10,15,0) and b.degrees()==(13,16,0)
    labels={tuple(map(int,p.coeffs())):k for p,k in fs if p!=f}
    expected={
        (-2,0,3):1,(-1,1):2,(-7,0,15):5,(-6,0,13):6,(-5,0,11):7,
        (2,3):8,(-5,0,9):8,(-3,0,7):9,(-4,0,7):9,(-2,0,5):10,
        (-2,3):33,(1,1):62,
    }
    assert labels==expected
    # Independent degree-75 irreducibility via the Rabin criterion at 373.
    p=373; F=nmod_poly([int(v)%p for v in f.coeffs()],p)
    assert F.degree()==75
    tt=nmod_poly([0,1],p);z=tt
    for i in range(1,76):
        z=z.pow_mod(p,F)
        if i in (15,25):assert (z-tt).gcd(F)==1
    assert z==tt
    print("Complete exact resultant factor pattern and degree-75 irreducibility mod373",flush=True)
    # Pinned finite place, selected before any real fibre evaluations.
    p,t,ee=131,25,1
    Q=nmod_poly([int(v)%p for v in f.coeffs()],p)
    assert Q.degree()==75 and not Q(t) and Q.derivative()(t)
    aa,bb=specialise(a,t,p),specialise(b,t,p)
    assert aa.degree()==10 and bb.degree()==13 and aa.gcd(bb)==nmod_poly([-ee,1],p)
    assert (2*t*t-1)%p and all((t*t*(2*i+5)-(i+2))%p for i in range(6))
    assert ee and poly(D,ee)%p
    data=cl(p,t,ee)
    assert data==(107,92,(0,1),[[97,1,29,30],[77,55,0,51],[88,14,21,30]])
    print("Simple finite place (131,25,1); unit coprime deflated second-clock cubics:",data,flush=True)
if __name__=='__main__':proof()
