import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math
from gates import Df,aslist,prim_uni,verify_patterns,m2u,fm
C=flint.fmpq_mpoly_ctx.get(['t','z','l'])
t,z,l=C.gens(); I=C.constant
CZ=flint.fmpz_mpoly_ctx.get(['t','z','l'])
def prim(p):
    D=p.to_dict(); den=math.lcm(*(int(v.q)for v in D.values()))
    A={k:int(v.p)*(den//int(v.q))for k,v in D.items()}
    c=math.gcd(*A.values());return CZ.from_dict({k:v//c for k,v in A.items()})
def cv(p,q):
    R=[I(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):R[i+j]+=x*y
    return R
f=cv(cv(cv([I(0),I(1)],[-t,I(1)]),[-2*t,I(1)]),[-t*z,I(1)])
hf=cv([-l,I(1)],f)
ell=[]
for j in range(1,6):
    q,r=divmod(t**(j-1)*(16*z**j-2**j*z**3*(3*z*z-15*z+20)),z*(z-2));assert not r;ell.append(q)
X=[2*l**(j-1)/(j+1)for j in range(1,6)]
Y=[sum((l**(j-k)*ell[k-1]for k in range(2,j+1)),I(0))/(j+1) for j in range(1,6)]
Q=[I(2)-40*l,360*l,-1200*l,1650*l,-792*l]
def dot(a,b):return sum((v*w for v,w in zip(a,b)),I(0))
S=[(dot(X,Q),dot(Y,Q)-ell[0]),(dot(X,hf[1:]),dot(Y,hf[1:]))]

R,r=divmod(16*Df(t*z)-z**3*(3*z*z-15*z+20)*Df(2*t),z-2);assert not r;R=prim(R)

DH=[-1,20,-120,300,-330,132]
F0=[(f[j+1] if j<4 else 0)+f[1]*D for j,D in enumerate(DH)]
assert not F0[0]
ff=[f[j] if j<len(f)else I(0)for j in range(6)]
h3=[a-l*b for a,b in zip(ff,F0)]

S.append((dot(X,h3[1:]),dot(Y,h3[1:])))

def pp(P):
    d=P.to_dict();g=math.gcd(*map(int,d.values()));return CZ.from_dict({k:int(v)//g for k,v in d.items()})
M01=prim(S[0][0]*S[1][1]-S[0][1]*S[1][0])
M02=prim(S[0][0]*S[2][1]-S[0][1]*S[2][0])
M12,rr=divmod(prim(S[1][0]*S[2][1]-S[1][1]*S[2][0]),CZ.gen(0)**3*CZ.gen(1));assert not rr
Ws=[pp(a.resultant(b,'l'))for a,b in [(M01,M02),(M01,M12),(M02,M12)]]
Ts=[]
for W in Ws:
    T=W.resultant(R,'z')
    Ts.append(prim_uni(flint.fmpz_poly([int(T.to_dict().get((j,0,0),0))for j in range(T.degrees()[0]+1)])))
assert [T.degree()for T in Ts]==[290,231,290]
G=Ts[0].gcd(Ts[1]).gcd(Ts[2])
x=flint.fmpz_poly([0,1]);P138,rr=divmod(G,x**52);assert not rr and P138.degree()==138

assert [x.degrees()for x in (M01,M02,M12)]==[(7,4,4),(7,4,5),(7,4,4)]
assert [x.degrees()for x in Ws]==[(60,36,0),(44,31,0),(60,36,0)]
print('repeated-inlet first-pair recurrence: exact t-resultants 290,231,290; common gcd t^52 * degree138')
verify_patterns(P138,[(13,[2,2,22,112]),(23,[9,13,15,19,35,47]),(61,[1,1,2,134])])

# Good place for the common characteristic-zero field.
pr,T,Z,Lam=29,17,5,28
P=fm(P138,pr);assert P.degree()==138 and P(T)==0 and P.derivative()(T)!=0
rf=m2u(R,pr,1,{0:T})
wz=[m2u(W,pr,1,{0:T})for W in Ws]
assert rf.degree()==4 and aslist(rf.gcd(wz[0]).gcd(wz[1]).gcd(wz[2]))==[(-Z)%pr,1]
ml=[m2u(Q,pr,2,{0:T,1:Z})for Q in (M01,M02,M12)]
assert [q.degree()for q in ml]==[4,5,4]
assert aslist(ml[0].gcd(ml[1]).gcd(ml[2]))==[(-Lam)%pr,1]
print('p29: P138 simple t17; Rf full z-degree four forces z5; original full-degree minors force lambda28')
def sv(poly,vals):
    s=0
    for m,q in poly.to_dict().items():
        a=int(q.p)*pow(int(q.q),-1,pr)%pr
        for x,j in zip(vals,m):a=a*pow(x,j,pr)%pr
        s=(s+a)%pr
    return s
v=(T,Z,Lam)
row=tuple(sv(k,v)for k in S[0])
assert row==(8,23)
eta=[row[1]*sv(a,v)-row[0]*sv(b,v)for a,b in zip(X,Y)]
assert any(k%pr for k in eta)
coeffs=[sv(x,v)for x in ell]
BJ=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)])
Bi=BJ.inv();assert all(k.q==1 for k in Bi.entries())
DM=flint.fmpq_mat([[i+2 if i==j else 0 for j in range(5)]for i in range(5)])
Th=Bi*DM*BJ
assert Th.tolist()==[[38,2,0,0,0],[-360,-3,3,0,0],[1200,0,-4,4,0],[-1650,0,0,-5,5],[792,0,0,0,-6]]
ctx=flint.nmod_mpoly_ctx.get(['u','w'],pr)
u,w=ctx.gens()
Rr,rem=divmod(16*Df(u*w)-w**3*(3*w*w-15*w+20)*Df(2*u),w-2)
assert not rem and Rr.degrees()==(5,4)
LR=[]
for j in range(1,6):
    h,r=divmod(u**(j-1)*(16*w**j-2**j*w**3*(3*w*w-15*w+20)),w*(w-2))
    assert not r;LR.append(h)
ZZ=flint.fmpz_mpoly_ctx.get(['u','w'])
U,W=ZZ.gens()
Rexact,rem=divmod(16*Df(U*W)-W**3*(3*W*W-15*W+20)*Df(2*U),W-2);assert not rem
assert max(3*i-5*j for i,j in Rexact.to_dict())==0
assert {j:int(v)for(i,j),v in Rexact.to_dict().items()if 3*i-5*j==0}=={0:8,3:42240}
assert sum(int(v)*W**j for(i,j),v in Rexact.to_dict().items()if i==5)==-10560*W**3*(W-4)
# Any constant row applied to B_J^(-1) ell_r has these universal root-growth bounds.
wl=[];wn=[]
for j in range(1,6):
    h,r=divmod(U**(j-1)*(16*W**j-2**j*W**3*(3*W*W-15*W+20)),W*(W-2));assert not r
    wl.append(max(3*i-5*k for i,k in h.to_dict()))
    shift=sum(int(v)*U**i*(4+W)**k for(i,k),v in h.to_dict().items())
    wn.append(max(i-k for i,k in shift.to_dict()))
assert wl==[0,-2,-4,-1,2] and wn==[0,1,2,3,3]
assert 5*3+max(wl)+max(wn)==20
Br=[sum(int(Bi[j,i])*LR[i]for i in range(5))for j in range(5)]
L=sum(a*b for a,b in zip(coeffs,Br))
Rd=sum(a*b for a,b in zip(eta,Br))
assert L.degrees()==Rd.degrees()==(4,3)
def rt(P):
    q=Rr.resultant(P,'w');assert q.degrees()[1]==0
    return flint.nmod_poly([int(q.to_dict().get((j,0),0))for j in range(q.degrees()[0]+1)],pr)
L20,Rd20=map(rt,[L,Rd])
assert L20.degree()==Rd20.degree()==20 and L20.gcd(Rd20).degree()==0
print('p29: actual nonzero recurrence row (8,23); two reflected unit-leading u-degree20 projections are coprime')

ph=[sum(int(Bi[j,i])*a for i,a in enumerate(coeffs))%pr for j in range(5)]
BF0=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+1))for j in range(1,6)]for i in range(1,6)])
K=Bi*BF0*Bi
assert all(q.q==1 for q in K.entries())
R0=[sum(int(Bi[j,i])*a for i,a in enumerate(eta))%pr for j in range(5)]
K0=[sum(int(K[j,i])*a for i,a in enumerate(eta))%pr for j in range(5)]
assert (ph,R0,K0)==([25,8,23,18,26],[14,25,24,23,9],[1,20,14,0,10])
U=flint.nmod_poly([0,1],pr)
toU=lambda row:flint.nmod_poly([row[0]]+[row[j]*(j+1)*2**j for j in range(1,5)],pr)
f,g,h=map(toU,[ph,R0,K0])
G=R0[0]*f-ph[0]*g;H=K0[0]*f-ph[0]*h
assert G.degree()==H.degree()==4 and G.gcd(H)==U
G,Gr=divmod(G,U);H,Hr=divmod(H,U)
assert not Gr and not Hr and aslist(G)==[7,28,17,13] and aslist(H)==[4,20,25,2]
assert G.degree()==H.degree()==3 and G.gcd(H).degree()==0
print("p29 fresh opposite: derivative guard 25, two u-normalized cubics coprime")
assert fm(P138,pr).gcd(Rd20).degree()==0
print("p29 both-repeat double-extremal projected cofactor also coprime to the degree138 field polynomial")
print("both-repeat or fresh-opposite rank-three exits and both-repeat double-extremal exit verified")
