"""Exact half-scale gates for the no-cross both-repeat zero-pool chart."""
import flint, itertools, math

def Df(x):return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1

def build_gates():
    C=flint.fmpq_mpoly_ctx.get(['t','u','z','w','X'])
    t,u,z,w,X=C.gens()
    CZ=flint.fmpz_mpoly_ctx.get(['t','u','z','w','X'])
    TZ=flint.fmpz_mpoly_ctx.get(['t','u'])
    def det(A):
        n=len(A);ans=C.constant(0)
        for p in itertools.permutations(range(n)):
            q=C.constant((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
            for i,j in enumerate(p):q*=A[i][j]
            ans+=q
        return ans
    def cx(p,j):return C.from_dict({(*k[:-1],0):v for k,v in p.to_dict().items()if k[-1]==j})
    def to_int_all(ps):
        den=math.lcm(*(int(v.q)for p in ps for v in p.to_dict().values()))
        ints=[{k:int(v.p)*(den//int(v.q))for k,v in p.to_dict().items()}for p in ps]
        g=math.gcd(*(v for p in ints for v in p.values()))
        return [CZ.from_dict({k:v//g for k,v in p.items()})for p in ints]
    def primitive(p):return to_int_all([p])[0]
    D=Df(X);K=(42*X**2*(1-X)**2*D.derivative('X'))%D
    J=(X-t)*(X-2*t)*(X-(1-u))*(X-(1-2*u))
    cols=[J*X**j%D for j in range(5)]
    M=[[cx(p,i)for p in cols]for i in range(5)]
    kk=[cx(K,i)for i in range(5)]
    Ns=[]
    for j in range(5):
        Mat=[[kk[i] if k==j else M[i][k]for k in range(5)]for i in range(5)]
        Ns.append(det(Mat))
    Ns=to_int_all(Ns)
    assert all(p.degrees()==(8,8,0,0,0) and len(p.to_dict())==81 for p in Ns)
    def repeat(a,b):
        q,r=divmod(16*Df(a*b)-b**3*(3*b*b-15*b+20)*Df(2*a),b-2);assert not r
        return primitive(q)
    Rf=repeat(t,z);Rr=repeat(u,w)
    tz,uz,zz,wz,Xz=CZ.gens()
    Ff=sum((p*(tz*zz)**i for i,p in enumerate(Ns)),CZ.constant(0))
    Fr=sum((p*(1-uz*wz)**i for i,p in enumerate(Ns)),CZ.constant(0))
    Af=Rf.resultant(Ff,'z');Ar=Rr.resultant(Fr,'w')
    assert Af.degrees()==(56,32,0,0,0) and Ar.degrees()==(32,56,0,0,0)
    def strip(A,g):
        q,r=divmod(C.from_dict(A.to_dict()),g);assert not r
        p=primitive(q)
        p=TZ.from_dict({k[:2]:v for k,v in p.to_dict().items()})
        if p.leading_coefficient()<0:p=-p
        return p
    AfR=strip(Af,Df(2*t)**4);ArR=strip(Ar,Df(2*u)**4)
    assert AfR.degrees()==(36,32) and ArR.degrees()==(32,36)
    assert len(AfR.to_dict())==len(ArR.to_dict())==1221
    assert ArR==TZ.from_dict({(j,i):v for (i,j),v in AfR.to_dict().items()})
    return Ns,Rf,Rr,AfR,ArR

def fm(p,pr):return flint.nmod_poly([int(x)%pr for x in p.coeffs()],pr)
def m2u(p,pr,var,args):
    coeff=[0]*(p.degrees()[var]+1)
    for k,v in p.to_dict().items():
        y=int(v)%pr
        for i,a0 in args.items():y=y*pow(a0,k[i],pr)%pr
        coeff[k[var]]=(coeff[k[var]]+y)%pr
    return flint.nmod_poly(coeff,pr)
def evalN(p,t0,u0,pr):
    return sum(int(v)*pow(t0,k[0],pr)*pow(u0,k[1],pr)for k,v in p.to_dict().items())%pr
def linr(p,pr):return -int(p[0])*pow(int(p[1]),-1,pr)%pr
def aslist(p):return [int(c)for c in p.coeffs()]
def good_place(Ns,Rf,Rr,pr,t0,u0):
    """Return a complete good residue test, or None if a fixed guard/gcd is bad."""
    x=flint.nmod_poly([0,1],pr)
    p=2*t0%pr;r=(1-u0)%pr;q=(1-2*u0)%pr
    orig=[t0,p,r,q];DD=Df(x)
    if not t0 or not u0 or len(set(orig))!=4 or DD.degree()!=5 or DD.gcd(DD.derivative()).degree()!=0 or any(DD(a)==0 for a in orig):return None
    M=flint.nmod_poly([evalN(k,t0,u0,pr)for k in Ns],pr)
    if M.degree()!=4:return None
    NN=M*pow(int(M[4]),-1,pr)
    Rfz=m2u(Rf,pr,2,{0:t0});Rrw=m2u(Rr,pr,3,{1:u0})
    if Rfz.degree()!=4 or Rrw.degree()!=4:return None
    gz=Rfz.gcd(NN.compose_mod(t0*x,Rfz))
    gw=Rrw.gcd(NN.compose_mod(1-u0*x,Rrw))
    if gz.degree()!=1 or gw.degree()!=1:return None
    z0=linr(gz,pr);w0=linr(gw,pr)
    a=t0*z0%pr;b=(1-u0*w0)%pr
    labs=orig+[a,b]
    if z0 in (0,1,2) or w0 in (0,1,2) or len(set(labs))!=6 or any(DD(y)==0 for y in labs):return None
    HC=(x-a)*(x-b)
    Hnew,rem=divmod(NN,HC)
    if rem or Hnew.degree()!=2 or Hnew.gcd(Hnew.derivative()).degree()!=0:return None
    HH=flint.nmod_poly([1],pr)
    for y in labs:HH*=x-y
    if Hnew.gcd(HH*DD).degree()!=0:return None
    g,ih,_=HH.xgcd(DD)
    if g.degree()!=0:return None
    Z=(42*x**2*(1-x)**2*DD.derivative()*ih*pow(int(g[0]),-1,pr))%DD
    if Z.degree()!=2 or Z*pow(int(Z[2]),-1,pr)!=Hnew:return None
    MC=flint.nmod_mpoly_ctx.get(['X','e'],pr);X,e=MC.gens()
    L3=(X-t0)*(X-r)*(X+int(Hnew[1])+e)
    FP=L3*(X-p)*(X-a);GP=L3*(X-q)*(X-b);D5=Df(X)
    def evx(P,x0):return MC.from_dict({(0,j):sum(int(c)*pow(x0,i,pr)for (i,k),c in P.to_dict().items()if k==j)%pr for j in range(P.degrees()[1]+1)})
    f=FP+evx(FP,0)*D5;g=GP-evx(GP,1)*D5
    jf=MC.from_dict({(i+1,j):int(c)*pow(i+1,-1,pr)%pr for(i,j),c in f.to_dict().items()})
    prod=g*jf
    I=flint.nmod_poly([sum(int(c)*pow(i+1,-1,pr)for(i,k),c in prod.to_dict().items()if k==j)%pr for j in range(prod.degrees()[1]+1)],pr)
    return {'pmod':pr,'t':t0,'u':u0,'z':z0,'w':w0,'labels':labs,'N':aslist(NN),'Hnew':aslist(Hnew),'I':aslist(I),'res':int(Hnew.resultant(I)),'Rfz':aslist(Rfz),'Rrw':aslist(Rrw),'gcdz':aslist(gz),'gcdw':aslist(gw)}

def prime_divisors(n):
    ans=[];d=2
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:ans.append(n)
    return ans

def irred_check(q,pr):
    n=q.degree();x=flint.nmod_poly([0,1],pr)%q
    targets={n//d for d in prime_divisors(n)}
    z=x
    for i in range(1,n+1):
        z=z.pow_mod(pr,q)
        if i in targets:assert (z-x).gcd(q).degree()==0
    assert z==x
def verify_patterns(F,patterns):
    poss=set(range(F.degree()+1))
    for pr,expected in patterns:
        reduction=fm(F,pr);assert reduction.degree()==F.degree()
        unit,fac=reduction.factor();prod=flint.nmod_poly([unit],pr);ds=[]
        for q,e in fac:
            assert e==1
            irred_check(q,pr)
            prod*=q;ds.append(q.degree())
        assert prod==reduction and sorted(ds)==expected
        sums={0}
        for d in ds:sums|={k+d for k in sums}
        poss&=sums
        print('irreducible degree pattern',pr,sorted(ds),'common possible degrees',len(poss))
    assert poss=={0,F.degree()}
def prim_uni(p):
    p=flint.fmpq_poly(p).numer();g=math.gcd(*(int(x)for x in p.coeffs()))
    p=flint.fmpz_poly([int(x)//g for x in p.coeffs()])
    return p if p.leading_coefficient()>0 else -p
