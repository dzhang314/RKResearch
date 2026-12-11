import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import Df,aslist,irred_check
import flint, math
C=flint.fmpz_mpoly_ctx.get(['t','u','z','w']);t,u,z,w=C.gens()
I=C.constant
def prim(p):
    return p//math.gcd(*map(int,p.to_dict().values())) if p else p
def conv(a,b):
    P=[I(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):P[i+j]+=x*y
    return P
def J(a,n):
    den=math.lcm(*(math.prod(range(j+1,j+n+1))for j in range(len(a))))
    return [I(0)]*n+[x*(den//math.prod(range(j+1,j+n+1)))for j,x in enumerate(a)],den
lcm=math.factorial(12)
assert all(lcm*math.factorial(i)*math.factorial(j)%math.factorial(i+j+1)==0 for i in range(5)for j in range(8))
def f(s,h):return conv(conv(conv([I(0),I(1)],[-s,I(1)]),[-2*s,I(1)]),[-s*h,I(1)])
fs,gs=f(t,z),f(u,w)
def ell(s,h):
    out=[]
    for j in range(1,6):
        q,r=divmod(16*h**j-2**j*h**3*(3*h*h-15*h+20),h*(h-2));assert not r
        out.append(s**(j-1)*q)
    return out
ef,er=ell(t,z),ell(u,w)
Rf,rem=divmod(16*Df(t*z)-z**3*(3*z*z-15*z+20)*Df(2*t),z-2);assert not rem
Rr,rem=divmod(16*Df(u*w)-w**3*(3*w*w-15*w+20)*Df(2*u),w-2);assert not rem
BJ=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)])
Bi=BJ.inv()
assert all(x.q==1 for x in Bi.entries())
pf=[sum(int(Bi[i,j])*er[j]for j in range(5))for i in range(5)]
prr=[sum(int(Bi[i,j])*ef[j]for j in range(5))for i in range(5)]
L=prim(sum(v*a for v,a in zip(ef,pf)))
jf3,_=J(fs,3)
H=prim(sum(a*b*(lcm*math.factorial(i)*math.factorial(j)//math.factorial(i+j+1))for i,a in enumerate(gs)for j,b in enumerate(jf3)))
E=prim(sum((16+(7-15*z)*2**(j+1))*t**j*v for j,v in enumerate(pf)))
C0=prim(sum((j+2)*a*v for j,(a,v) in enumerate(zip(ef,pf))))
C1=prim(sum((j+2)*a*v for j,(a,v) in enumerate(zip(er,prr))))
assert H.degrees()==(3,3,1,1) and L.degrees()==(4,4,3,3)
assert E.degrees()==(4,4,1,3) and C0.degrees()==C1.degrees()==(4,4,3,3)
def reflect(P):return C.from_dict({(u,t,w,z):int(v)for(t,u,z,w),v in P.to_dict().items()})
assert reflect(Rf)==Rr and reflect(H)==H and reflect(L)==L and reflect(C0)==C1

# The second row r_f kills f and Xf by support, and kills Jf by these exact values.
j1,q1=J(fs,1)
def ev(P,x):return sum(a*x**j for j,a in enumerate(P))
assert 60*ev(j1,t)==q1*t**5*(7-15*z)
assert 15*ev(j1,2*t)==-4*q1*t**5
assert not sum(v*a for v,a in zip(ef,fs[1:]+[I(0)]))
assert not sum(v*a for v,a in zip(ef,[I(0)]+fs[1:]))
assert not sum(v*a for v,a in zip(ef,j1[1:]))

def zproj(P):return prim(P.resultant(H,'z'))
A,B,F,V0,V1=map(zproj,[Rf,L,E,C0,C1])
assert [p.degrees()for p in (A,B,F,V0,V1)]==[(14,12,0,4),(11,13,0,6),(7,7,0,4),(11,13,0,6),(11,13,0,6)]
V=flint.fmpz_mpoly_ctx.get(['u','w'])
def uv(P,ctx=V):
    assert all(k[0]==k[2]==0 for k in P.to_dict())
    return ctx.from_dict({(k[1],k[3]):int(v)for k,v in P.to_dict().items()})
r=uv(Rr)

# When u tends to +infinity, three roots of Rr are O(u^(-5/3)).
# In Rr(u,u^(-5/3)Y) no positive-growth powers survive; its limit is below.
assert max(3*i-5*j for i,j in r.to_dict())==0
assert {j:int(v)for(i,j),v in r.to_dict().items()if 3*i-5*j==0}=={0:8,3:42240}
v,w0=V.gens()
leader=V.from_dict({(0,j):int(c)for(i,j),c in r.to_dict().items()if i==5})
assert leader==-10560*w0**3*(w0-4)
def weights(P):
    # Compute the shifted support separately in every t coefficient. Cancellation
    # between different t powers is neither allowed nor needed in this bound.
    shifted=sum(int(a)*t**i*u**j*(w+4)**l for(i,j,k,l),a in P.to_dict().items())
    return max(3*j-5*l for (i,j,k,l) in P.to_dict()),max(j-l for (i,j,k,l) in shifted.to_dict())
assert weights(A)==(24,12) and weights(B)==(20,12)
m=B.degrees()[0]*A.degrees()[3]+A.degrees()[0]*B.degrees()[3]
cap=5*m+B.degrees()[0]*sum(weights(A))+A.degrees()[0]*sum(weights(B))
assert m==128 and cap==1484
P=29
MC=flint.nmod_mpoly_ctx.get(C.names(),P)
RC=flint.nmod_mpoly_ctx.get(['u','w'],P)
def mod(P0,ctx):return ctx.from_dict({k:int(v)%P for k,v in P0.to_dict().items()})
def project(G,H0):
    g,h=mod(G,MC),mod(H0,MC)
    assert g.degrees()[0]==G.degrees()[0] and h.degrees()[0]==H0.degrees()[0]
    wb=G.degrees()[0]*H0.degrees()[3]+H0.degrees()[0]*G.degrees()[3]
    s=uv(g.resultant(h,'t'),RC)
    # This is both the general integer w-degree cap and an attained modular degree.
    assert s.degrees()[1]==wb
    rr=mod(r,RC);assert rr.degrees()==(5,4)
    z0=s.resultant(rr,'w');assert z0.degrees()[1]==0
    T=flint.nmod_poly([int(z0.to_dict().get((j,0),0))for j in range(z0.degrees()[0]+1)],P)
    return T,s

T0,S0=project(A,B)
assert T0.degree()==cap
print('both-repeat projection: integer u degree cap attained at 29 = 1484; w degree 128')
def checked_factors(g,p=None):
    unit,fac=g.factor()
    h=1
    for f,e in fac:
        if p is None:assert f.is_irreducible()
        else:irred_check(f,p)
        h*=f**e
    assert h*unit==g
    return fac

def polspec(P,fc,var,vals,degs=None):
    pc=flint.fq_default_poly_ctx(fc)
    raw=P.to_dict()
    if degs is None:ds=P.degrees()
    else:ds=degs
    jmax=max(0,ds[var]);cs=[fc(0)for _ in range(jmax+1)]
    for m,b in raw.items():
        cb=fc(int(b))
        for i,s in vals.items():
            if s is None:
                if m[i]!=ds[i]:cb=fc(0);break
            elif m[i]:cb*=s**int(m[i])
        cs[m[var]]+=cb
    return pc(cs)
def roots_common(c,pols,dgs,pr):
    assert dgs is None or len(pols)==len(dgs)
    gd=None
    if dgs is not None and all(F.degree()<d for F,d in zip(pols,dgs)):
        yield c,None,(lambda x:x)
    for F in pols:
        if F:
            gd=F if gd is None else F.gcd(gd)
            if gd.degree()==0:return
    if gd is None: raise RuntimeError('Infinite affine fiber')
    d=c.degree()
    for q,e in checked_factors(gd):
        if q.degree()==1:
            yield c,-q[0]/q[1],(lambda x:x)
        else:
            ext=flint.fq_default_ctx(p=pr,degree=d*q.degree())
            xp=flint.fq_default_poly_ctx(ext)
            cq=xp([ext(int(j))for j in c.modulus()])
            q0=checked_factors(cq)[0][0];assert q0.degree()==1
            a=-q0[0]/q0[1]
            def cast(x,ext=ext,a=a):
                if x is None:return None
                y=ext(0)
                for j in reversed(x.polynomial().coeffs()):y=y*a+ext(int(j))
                return y
            qq=xp([cast(h)for h in q.coeffs()])
            qq0=checked_factors(qq)[0][0];assert qq0.degree()==1
            v=-qq0[0]/qq0[1];assert cq(a).is_zero() and qq(v).is_zero()
            yield ext,v,cast
def facroots(A,p):
    for f,e in checked_factors(A,p):
        if f.degree()==1:
            fc=flint.fq_default_ctx(p=p,degree=1)
            yield fc,fc(-int(f[0])*pow(int(f[1]),-1,p)),int(f.degree())
        else:
            fc=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(aslist(f)))
            u=fc.gen();assert sum((fc(int(j))*u**i for i,j in enumerate(f.coeffs())),fc(0)).is_zero()
            yield fc,u,int(f.degree())

data=[(project(A,Q),project(B,Q))for Q in (F,V0,V1)]
print('modular projection degrees EF = (868,808), generic = (1484,1363,1484,1342)')
assert [h[0].degree()for x in data for h in x]==[868,808,1484,1363,1484,1342]
expected={'exception':(239,16,16,12,0),'generic':(756,18,18,12,0)}
for mode,ids in [('exception',[0]),('generic',[1,2])]:
    T=T0;bottom=[S0]
    for i in ids:
        (Ta,Sa),(Tb,Sb)=data[i]
        T=T.gcd(Ta).gcd(Tb)
        bottom.extend([Sa,Sb])
    un=wn=tn=zn=winf=zinf=0
    for c,uu,_ in facroots(T,P):
        un+=1
        wp=[polspec(Q,c,1,{0:uu})for Q in [r]+bottom]
        wd=[Q.degrees()[1]for Q in [r]+bottom]
        for cw,ww,castw in roots_common(c,wp,wd,P):
            wn+=1
            if ww is None:winf+=1
            U=castw(uu)
            tp=[polspec(Q,cw,0,{1:U,3:ww})for Q in [A,B]+[(F,V0,V1)[i]for i in ids]]
            assert any(tp),'positive-dimensional affine t fiber'
            for ct,tt,castt in roots_common(cw,tp,None,P):
                tn+=1
                Ut,W=map(castt,(U,ww))
                pols=[Rf,H,L]+[(E,C0,C1)[i]for i in ids]
                zp=[polspec(Q,ct,2,{0:tt,1:Ut,3:W})for Q in pols]
                zd=[Q.degrees()[2]for Q in pols]
                for cz,zz,castz in roots_common(ct,zp,zd,P):
                    zn+=1
                    if zz is None:zinf+=1
    assert (T.degree(),un,wn,tn,zn)==expected[mode] and winf==zinf==0
    print(mode,'common u-degree',T.degree(),'orbit counts',un,wn,tn,zn,'infinite w,z',winf,zinf)
print('both genuine repeats, zero three-step payment and both end advances zero on their first two reads: impossible')
