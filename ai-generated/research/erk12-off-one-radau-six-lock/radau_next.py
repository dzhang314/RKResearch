"""Exact finite-place check for the complementary Radau-six next receiver."""
from radau_common import *
from singular_second import specialise
from flint import nmod_poly
DEL=2561328
def module_poly(e0,d0,p,f):
    aa=[0]*(f.degrees()[2]+1)
    for (i,j,k),v in f.terms():
        aa[k]=(aa[k]+(int(v)%p)*pow(e0,i,p)*pow(d0,j,p))%p
    return nmod_poly(aa,p)

def check(p,dd,ee):
    N=lambda a:nmod_poly(a,p)
    T=N([0,1])
    u=lambda a:pow(int(a)%p,-1,p)
    J4=N([int(v(ee,dd,0))*u(462)%p if not isinstance(v,int)else v*u(462)%p for v in J])
    if J4.degree()!=4 or not (J4(dd) and J4(1)) or J4.gcd(J4.derivative())!=1:return
    h0=module_poly(ee,dd,p,A)
    if not h0:return
    BP=module_poly(ee,dd,p,B)*DEL*u(int(h0[0]))
    assert BP.degree()==5 and BP(1)==0 and int(BP[5])==(-DEL)%p
    gg,VI,rem=BP.xgcd(J4)
    if gg!=1:return
    M=[]
    js=list(map(int,J4.coeffs()))
    for v in range(5):
        JQ=N(js[v+1:])
        R=(-(BP*JQ)%J4)-DEL*js[v]*J4
        R=R.integral()
        R-=int(R(1))
        Y=((T-dd)*R*VI)%J4-js[v]*u(5)*T
        M.append([int(Y[i])for i in range(1,4)])
    check0=[]
    for v in zip(*M,strict=True):
        p0,r=divmod(N(list(v)),T-dd)
        assert not r
        check0.append(p0)
    for i in range(1,3):
      for j in range(i):
        if check0[i].degree()==check0[j].degree()==3 and check0[i].gcd(check0[j])==1:
            return (j,i),[list(map(int,v.coeffs()))for v in check0]

def proof():
    from fractions import Fraction as Fr
    # Orthogonality and a live exact ordinary order-11 discrepancy.
    g=list(map(lambda u:Fr(u,462),R5))
    assert all(sum(v/(i+j+2)for i,v in enumerate(g))==0 for j in range(5))
    assert sum(v/(i+7)for i,v in enumerate(g))==Fr(1,DEL)
    fr=relation();assert len(fr)==1
    G,fac=fr[0];assert len(fac)==1
    H,k=fac[0];assert H.degree()==35 and k==1
    p=277
    A0=nmod_poly([int(v)%p for v in H.coeffs()],p)
    assert A0.degree()==35
    x=nmod_poly([0,1],p);v=x
    for i in range(1,36):
        v=v.pow_mod(p,A0)
        if i in (5,7):assert (v-x).gcd(A0)==1
    assert v==x
    print("Exact ordinary Radau-six top discrepancy 1/2561328; irreducible degree-35 complementary factor mod277.",flush=True)
    p,t,ee=101,14,36
    h=nmod_poly([int(v)%p for v in H.coeffs()],p)
    assert h.degree()==35 and not h(t) and h.derivative()(t)
    E0,S0=specialise(U,t,p),specialise(G,t,p)
    assert E0.degree()==5 and S0.degree()==13 and E0.gcd(S0)==nmod_poly([-ee,1],p)
    out=check(p,t,ee)
    assert out==((0,1),[[28,90,76,91],[85,96,72,56],[0,50,34,63]])
    print("Simple (101,14,36) place; deflated next cubics:",out,flush=True)
    singular()

if __name__=='__main__':proof()
