from gates import *
Ns,Rf,Rr,AfR,ArR=build_gates()
print('common Cramer numerators bidegrees (8,8); two stripped repeat gates (36,32),(32,36)')
coeff=[0]*69
for (i,j),v in AfR.to_dict().items():coeff[i+j]+=int(v)
P=flint.fmpq_poly(coeff);assert P.degree()==68
T=flint.fmpq_poly([0,1]);Q1,r=divmod(Df(2*T),4*T-1);assert not r
Q2,r=divmod(Df(T),2*T-1);assert not r
f,r=divmod(P,Q1**3*Q2**4);assert not r and f.degree()==40
F=prim_uni(f)
print('exact diagonal degree68 / guarded quartics powers3,4 = degree40')
verify_patterns(F,[(19,[3,6,7,24]),(31,[1,3,6,30]),(37,[2,5,16,17]),(41,[1,1,3,35])])
print('degree40 factor irreducible over Q')
pr,t0,u0=41,9,9
Pmod=fm(F,pr);assert Pmod.degree()==40 and Pmod(t0)==0 and Pmod.derivative()(t0)!=0
o=good_place(Ns,Rf,Rr,pr,t0,u0);assert o
assert o['z']==o['w']==5 and o['gcdz']==o['gcdw']==[36,1]
assert o['Rfz']==o['Rrw']==[8,40,3,4,16]
assert o['labels']==[9,18,33,24,4,38]
assert o['N']==[28,28,14,39,1] and o['Hnew']==[25,40,1]
assert o['I']==[13,10,31] and o['res']==2
print('good place p=41, t=u=9, unique z=w=5; both repeat quartic leaders units')
print('six distinct nonfixed labels',o['labels'],'remaining degree-four hull',o['N'])
print('monic new quadratic',o['Hnew'],'silent diagonal polynomial',o['I'],'resultant 2')
print('both-repeat no-cross equal-scale zero-pool chart excluded')

# Asymmetric half scales: use the symmetric variables s=t+u and p=t*u.
TZ=flint.fmpz_mpoly_ctx.get(['t','u']);t,u=TZ.gens()
Csp=flint.fmpz_mpoly_ctx.get(['s','p']);s,p=Csp.gens()
powers=[Csp.constant(2),s]
while len(powers)<=40:powers.append(s*powers[-1]-p*powers[-2])
def conv(f):
    d=f.to_dict();r=Csp.constant(0)
    for (i,j),v in d.items():
        assert d.get((j,i),0)==v
        if i<j:continue
        r+=v*p**j*(powers[i-j] if i>j else 1)
    return r
AA,rem=divmod(AfR-ArR,t-u);assert not rem
S=conv(AfR+ArR);A=conv(AA)
assert S.degrees()==(36,34) and A.degrees()==(35,33)
assert len(S.to_dict())==697 and len(A.to_dict())==662
print('asymmetric symmetric-variable gates (36,34),(35,33)')

# Exact integer resultant by finite-field CRT with a proved absolute coefficient bound.
ds,da=S.degrees()[1],A.degrees()[1]
sd={k:int(v)for k,v in S.to_dict().items()};ad={k:int(v)for k,v in A.to_dict().items()}
bound=math.factorial(ds+da)*sum(abs(v)for v in sd.values())**da*sum(abs(v)for v in ad.values())**ds
assert bound.bit_length()==10854
modulus=1;coeff=[];prime=2**61-1;count=0
while modulus<=2*bound:
    while not flint.fmpz(prime).is_prime():prime+=2
    pr=prime;prime+=2
    CM=flint.nmod_mpoly_ctx.get(['s','p'],pr)
    mS=CM.from_dict({k:v%pr for k,v in sd.items()if v%pr})
    mA=CM.from_dict({k:v%pr for k,v in ad.items()if v%pr})
    # Preserve the formal Sylvester degrees under reduction.
    if mS.degrees()[1]!=ds or mA.degrees()[1]!=da:continue
    rr=mS.resultant(mA,'p');data=rr.to_dict()
    assert all(j==0 for i,j in data)
    if len(coeff)<rr.degrees()[0]+1:coeff.extend([0]*(rr.degrees()[0]+1-len(coeff)))
    iv=pow(modulus%pr,-1,pr)
    coeff=[x+modulus*(((int(data.get((i,0),0))-x%pr)*iv)%pr)for i,x in enumerate(coeff)]
    modulus*=pr;count+=1
assert count==178 and modulus.bit_length()==10859 and modulus>2*bound
coeff=[x if x<=modulus//2 else x-modulus for x in coeff]
assert all(abs(x)<=bound for x in coeff)
RR=flint.fmpz_poly(coeff);assert RR.degree()==1126
print('CRT resultant bound bits10854, 178 distinct proven primes, modulus bits10859, exact degree1126')
constant,fac=RR.factor()
prod=flint.fmpz_poly([constant])
for f,m in fac:prod*=f**m
assert prod==RR
small=sorted([(f,m)for f,m in fac if f.degree()<20],key=lambda fm:(fm[0].degree(),fm[1],tuple(int(x)for x in fm[0].coeffs())))
expected=[(4,3),(4,6),(4,9),(4,9),(4,12),(4,12),(4,12),(4,16),(4,16),(8,12)]
assert [(f.degree(),m)for f,m in small]==expected
F154=next(f for f,m in fac if f.degree()==154 and m==1)
F496=next(f for f,m in fac if f.degree()==496 and m==1)
assert len(fac)==12
print('factor inventory',expected,'and degree154,496')

# Exact small-factor common-root guard. All inversions in the quotient are verified units.
def small_guard(fieldpoly,Spoly,Apoly,Gpoly):
    mod=flint.fmpq_poly(fieldpoly)
    def tr(a):
        while a and not a[-1]:a.pop()
        return a
    def inv(a):
        g,q,_=a.xgcd(mod);assert g.degree()==0
        r=(q/g[0])%mod;assert (a*r)%mod==1
        return r
    def norm(a):
        a=tr(a)
        if not a:return []
        iv=inv(a[-1]);return [(b*iv)%mod for b in a]
    def qr(a,b):
        a=a[:];b=norm(b)
        quot=[flint.fmpq_poly([0])for _ in range(max(0,len(a)-len(b)+1))]
        while len(a)>=len(b) and a:
            c=a[-1];shift=len(a)-len(b);quot[shift]=c
            for k,q in enumerate(b):a[k+shift]=(a[k+shift]-c*q)%mod
            tr(a)
        return tr(quot),a
    def gcd(a,b):
        a=norm(a);b=norm(b)
        while b:a,b=b,norm(qr(a,b)[1])
        return norm(a)
    def evalp(p):
        grouped=[{}for _ in range(p.degrees()[1]+1)]
        for (i,j),v in p.to_dict().items():grouped[j][i]=int(v)
        return tr([flint.fmpq_poly([d.get(i,0)for i in range(max(d,default=0)+1)])%mod for d in grouped])
    g=gcd(evalp(Spoly),evalp(Apoly));assert len(g)>=2
    deriv=[(g[i]*i)%mod for i in range(1,len(g))]
    rep=gcd(g,deriv)
    rad,r=qr(g,rep);assert not r
    rad=norm(rad)
    assert len(rad)==2
    assert gcd(rad,evalp(Gpoly))==rad
    return len(g)-1
G=t*u*(t+u-1)*(2*t+2*u-1)*(t+2*u-1)*(2*t+u-1)*(t-u)**2*Df(t)*Df(u)*Df(2*t)*Df(2*u)
GS=conv(G);assert GS.degrees()==(16,13)
for f,m in small:
    d=small_guard(f,S,A,GS)
    print('small factor degree',f.degree(),'multiplicity',m,'common gcd degree',d,'radical covered by early-label guard')
print('all ten small factors excluded exactly')

# Irreducibility of the two remaining large factors, then completely guarded places.
print('degree154 irreducibility')
verify_patterns(F154,[(17,[1,1,75,77]),(19,[1,2,2,5,6,9,129]),(31,[1,5,44,104]),(41,[4,5,9,23,113])])
print('degree496 irreducibility')
verify_patterns(F496,[(23,[1,1,2,2,20,31,63,153,223]),(29,[1,1,4,5,8,8,12,19,20,97,112,209]),(31,[1,3,5,20,64,81,124,198]),(37,[1,1,2,11,21,44,416]),(41,[3,4,5,7,23,37,164,253]),(47,[2,10,15,469])])

def sym_place(F,s0,p0,ordered):
    pr=37
    P=fm(F,pr);assert P.degree()==F.degree() and P(s0)==0 and P.derivative()(s0)!=0
    Sp=m2u(S,pr,1,{0:s0});Ap=m2u(A,pr,1,{0:s0})
    assert Sp.degree()==34 and Ap.degree()==33
    g=Sp.gcd(Ap)
    assert aslist(g)==[(-p0)%pr,1]
    x=flint.nmod_poly([0,1],pr)
    t0,u0=ordered[0]
    assert t0!=u0 and (x-t0)*(x-u0)==x*x-s0*x+p0
    assert ordered==[(t0,u0),(u0,t0)]
    return ordered
pairs=sym_place(F154,25,2,[(15,10),(10,15)])
pr=37;x=flint.nmod_poly([0,1],pr);DD=Df(x)
assert DD.degree()==5 and DD.gcd(DD.derivative()).degree()==0
for (t0,u0),en,eg in zip(pairs,[[0,3,27,24,1],[18,15,31,9,1]],[[3,1],[33,1]]):
    early=[t0,2*t0%pr,(1-u0)%pr,(1-2*u0)%pr]
    assert t0 and u0 and len(set(early))==4 and all(DD(h)!=0 for h in early)
    N=flint.nmod_poly([evalN(k,t0,u0,pr)for k in Ns],pr);assert N.degree()==4
    N*=pow(int(N[4]),-1,pr);assert aslist(N)==en
    assert N.gcd(DD).degree()==0 and N.gcd(N.derivative()).degree()==0
    Rff=m2u(Rf,pr,2,{0:t0});Rrr=m2u(Rr,pr,3,{1:u0})
    assert Rff.degree()==Rrr.degree()==4
    gf=Rff.compose_mod(x*pow(t0,-1,pr),N)
    gr=Rrr.compose_mod((1-x)*pow(u0,-1,pr),N)
    assert aslist(N.gcd(gf))==aslist(N.gcd(gr))==eg
    print('degree154 collision place 37, s=25,p=2, t,u',t0,u0,'monic N',en,'same unique physical gcd',eg)
# In the actual squarefree N algebra, two distinct required roots imply adjugate product zero.
# At these reductions both multiplication maps have rank3 and the same unique root, so product nonzero.
print('degree154 excluded by nonzero adjugate product at its good collision place')

pairs=sym_place(F496,8,26,[(33,12),(12,33)])
for (t0,u0),ez,ew,eN,eH,eI in zip(pairs,[9,20],[20,9],[[15,25,33,0,1],[0,16,2,33,1]],[[10,21,1],[32,14,1]],[[13,22,25],[23,2,25]]):
    o=good_place(Ns,Rf,Rr,37,t0,u0);assert o
    assert (o['z'],o['w'])==(ez,ew)
    assert o['N']==eN and o['Hnew']==eH and o['I']==eI and o['res']==22
    print('degree496 good place 37, s=8,p=26, t,u',t0,u0,'z,w',ez,ew,'Hnew',eH,'I',eI,'resultant22')
print('degree496 excluded by actual silent diagonal')
print('entire both-repeat no-cross zero-pool chart excluded')
