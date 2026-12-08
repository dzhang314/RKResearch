import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-fresh-pair-norm-and-exits"))
from gates import *
from fresh_gate import dval,lagrange_val
Ns,Rf,Rr,Af,Ar=build_gates()
C=flint.fmpz_mpoly_ctx.get(['t','u','X']);t,u,X=C.gens()
N=[C.from_dict({(k[0],k[1],0):v for k,v in q.to_dict().items()})for q in Ns]
Nnum=sum((q*X**i for i,q in enumerate(N)),C.constant(0))
r=1-u;S=r+X;P=r*X
Dder=660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20
K=t*Dder*P**2-(4*t*t-2*t*S+P)*((20*t-2)*P-t*S)
assert K.degrees()==(5,2,2)
G=Nnum.resultant(K,'X')
TZ=flint.fmpz_mpoly_ctx.get(['t','u'])
G=TZ.from_dict({k[:2]:v for k,v in G.to_dict().items()})
assert G.degrees()==(36,24) and len(G.to_dict())==925
d=G.to_dict();g=math.gcd(*(int(x)for x in d.values()))
G=TZ.from_dict({k:int(v)//g for k,v in d.items()})
if G.leading_coefficient()<0:G=-G
print('known cross fresh quadratic test (5,2,2); primitive resultant gate (36,24), 925 terms')

# Exact resultant of the two bivariate gates with the proved coefficient bound.
ds,da=G.degrees()[1],Ar.degrees()[1]
gd={k:int(v)for k,v in G.to_dict().items()};ad={k:int(v)for k,v in Ar.to_dict().items()}
bound=math.factorial(ds+da)*sum(abs(v)for v in gd.values())**da*sum(abs(v)for v in ad.values())**ds
assert bound.bit_length()==9347
M=1;coeff=[];pstart=2**61-1;count=0
while M<=2*bound:
    while not flint.fmpz(pstart).is_prime():pstart+=2
    pr=pstart;pstart+=2
    CM=flint.nmod_mpoly_ctx.get(['t','u'],pr)
    mG=CM.from_dict({k:v%pr for k,v in gd.items()if v%pr})
    mA=CM.from_dict({k:v%pr for k,v in ad.items()if v%pr})
    if mG.degrees()[1]!=ds or mA.degrees()[1]!=da:continue
    rr=mG.resultant(mA,'u');data=rr.to_dict()
    assert all(j==0 for i,j in data)
    if len(coeff)<rr.degrees()[0]+1:coeff.extend([0]*(rr.degrees()[0]+1-len(coeff)))
    iv=pow(M%pr,-1,pr)
    coeff=[x+M*(((int(data.get((i,0),0))-x%pr)*iv)%pr)for i,x in enumerate(coeff)]
    M*=pr;count+=1
assert count==154 and M.bit_length()==9395 and M>2*bound
coeff=[x if x<=M//2 else x-M for x in coeff]
assert all(abs(x)<=bound for x in coeff)
Res=flint.fmpz_poly(coeff);assert Res.degree()==2064
print('exact CRT resultant degree2064, bound bits9347, primes154, modulus bits9395')
T=flint.fmpq_poly([0,1])
q,rem=divmod(flint.fmpq_poly(Res),Df(T)**56*Df(2*T)**56)
assert not rem and q.degree()==1504
F=prim_uni(q)
unit,fac=F.factor();prod=flint.fmpz_poly([unit])
for q,m in fac:prod*=q**m
assert prod==F and sorted((q.degree(),m)for q,m in fac)==[(340,1),(1164,1)]
P340=next(q for q,m in fac if q.degree()==340)
P1164=next(q for q,m in fac if q.degree()==1164)
print('exact guarded factorization D5(t)^56 D5(2t)^56 leaves degree340 and1164')
print('degree340 irreducibility')
verify_patterns(P340,[(19,[2,5,65,268]),(23,[1,1,1,1,2,12,12,14,21,21,31,223]),(29,[4,4,59,273]),(37,[1,1,3,3,46,140,146])])
print('degree1164 irreducibility')
verify_patterns(P1164,[(19,[1,2,3,4,6,9,18,47,51,159,864]),(31,[8,10,69,327,353,397]),(37,[3,22,315,411,413])])

def place(F,pr,t0,u0):
    P=fm(F,pr);assert P.degree()==F.degree() and P(t0)==0 and P.derivative()(t0)!=0
    g=m2u(G,pr,1,{0:t0});a=m2u(Ar,pr,1,{0:t0})
    assert g.degree()==24 and a.degree()==36
    gd=g.gcd(a);assert aslist(gd)==[(-u0)%pr,1]
    r=(1-u0)%pr;p=2*t0%pr;q=(1-2*u0)%pr
    early=[t0,p,r,q]
    assert t0 and u0 and r and len(set(early))==4 and all(dval(x,pr)for x in early)
    x=flint.nmod_poly([0,1],pr);DD=Df(x)
    assert DD.degree()==5 and DD.gcd(DD.derivative()).degree()==0
    N=flint.nmod_poly([evalN(n,t0,u0,pr)for n in Ns],pr);assert N.degree()==4
    N*=pow(int(N[4]),-1,pr)
    assert N.gcd(N.derivative()).degree()==0 and N.gcd(DD).degree()==0
    KK=m2u(K,pr,2,{0:t0,1:u0})
    R=m2u(Rr,pr,3,{1:u0});assert R.degree()==4
    gf=N.gcd(KK);gr=N.gcd(R.compose_mod((1-x)*pow(u0,-1,pr),N))
    assert gf.degree()==gr.degree()==1
    return early,N,gf,gr

early,N,gf,gr=place(P340,23,21,2)
assert early==[21,19,22,20] and aslist(N)==[16,2,10,19,1]
assert aslist(gf)==aslist(gr)==[19,1]
print('degree340 good place23 t21,u2, N',aslist(N),'same unique physical gcd',aslist(gf))
print('degree340 excluded by exact zero adjugate product and nonzero collision reduction')

early,N,gf,gr=place(P1164,19,11,7)
assert early==[11,3,13,6] and aslist(N)==[0,11,8,3,1]
assert aslist(gf)==[11,1] and aslist(gr)==[0,1]
pr,t0,u0=19,11,7
b,c=linr(gf,pr),linr(gr,pr);assert (b,c)==(8,0)
all_early=early+[b,c]
assert len(set(all_early))==6 and all(dval(x,pr)for x in all_early) and b and c!=1
x=flint.nmod_poly([0,1],pr);DD=Df(x)
Hnew,rem=divmod(N,(x-b)*(x-c));assert not rem and Hnew.degree()==2
H=flint.nmod_poly([1],pr)
for y in all_early:H*=x-y
assert Hnew.gcd(H*DD).degree()==0 and Hnew.gcd(Hnew.derivative()).degree()==0
g,ih,_=H.xgcd(DD);assert g.degree()==0
Z=(42*x*x*(1-x)**2*DD.derivative()*ih*pow(int(g[0]),-1,pr))%DD
assert Z.degree()==2 and Z*pow(int(Z[2]),-1,pr)==Hnew and aslist(Hnew)==[1,11,1]
r=(1-u0)%pr;p=2*t0%pr;q=(1-2*u0)%pr
xs=[t0,p,r,b];ys=[t0**3%pr,-4*t0**3%pr,r*r*(p-r)%pr,b*b*(p-b)%pr]
assert all(ys)
tau=-ys[2]*(u0**3%pr)*pow(dval(r,pr),-1,pr)%pr
d0=[dval(z,pr)*z*pow(y,-1,pr)%pr for z,y in zip(xs,ys)]
d1=[dval(z,pr)*pow(y,-1,pr)%pr for z,y in zip(xs,ys)]
e=flint.nmod_poly([0,1],pr);AA=[];BB=[]
for z,Lr in [(q,-4*u0**3%pr),(c,(1-c)**2*(c-q)%pr)]:
    assert Lr
    R0=lagrange_val(xs,ys,z,pr)
    P0=lagrange_val(xs,d0,z,pr);P1=lagrange_val(xs,d1,z,pr)
    AA.append((r-e)*R0+tau*dval(z,pr)*(z-e)*pow(Lr,-1,pr))
    BB.append(-tau*(P0-e*P1)-(r-e)*Lr)
E=AA[0]*BB[1]-AA[1]*BB[0]
assert aslist(E)==[10,6,12] and int(Hnew.resultant(E))==17
print('degree1164 good place19 t11,u7, b8,c0, Hnew',aslist(Hnew),'square determinant',aslist(E),'resultant17')
print('one-fresh noninitial harmonic cross zero-pool chart excluded')
