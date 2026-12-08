from fresh_gate import *
d=pair_norm()
print('generic unordered-pair norm degrees (30,6,6,5,5), coefficient total degree6, 1925 terms')
Ns,Rf,Rr,Af,Ar=build_gates()
F=no_cross_fresh_gate(d,Ns)
def diag(p):
    c=[0]*(sum(p.degrees())+1)
    for (i,j),v in p.to_dict().items():c[i+j]+=int(v)
    return flint.fmpz_poly(c)
Fd,Ad=diag(F),diag(Ar)
assert Fd.degree()==126 and Ad.degree()==68
g=Fd.gcd(Ad);assert g.degree()==28
T=flint.fmpq_poly([0,1]);Q1,r=divmod(Df(2*T),4*T-1);assert not r
Q2,r=divmod(Df(T),2*T-1);assert not r
assert prim_uni(g)==prim_uni(Q1**3*Q2**4)
print('one-fresh no-cross equal scales: diagonal gate degrees126,68, common gcd exactly guarded degree28')

Ns,F,Rr=shared_fresh_gate(d)
print('shared-half Cramer numerators (16,4), fresh gate (126,24), 2875 terms')
A=Rr.resultant(F,'w');assert A.degrees()==(552,0)
Au=flint.fmpz_poly([int(A.to_dict().get((i,0),0))for i in range(553)])
q,r=divmod(flint.fmpq_poly(Au),Df(2*(1-T))**24);assert not r and q.degree()==432
P=prim_uni(q)
print('shared-half exact resultant degree552 / guarded D5(2(1-t))^24 = degree432')
verify_patterns(P,[(19,[2,15,80,111,224]),(23,[2,2,7,18,52,56,138,157]),(31,[1,10,36,109,109,167])])
pr,t0=71,28
r=fm(P,pr);assert r.degree()==432 and r(t0)==0 and r.derivative()(t0)!=0
rr=m2u(Rr,pr,1,{0:t0});ff=m2u(F,pr,1,{0:t0})
assert rr.degree()==4 and aslist(rr)==[8,64,25,53,57]
g=rr.gcd(ff);assert aslist(g)==[10,1]
w0=linr(g,pr);assert w0==61
u0=(1-t0)%pr;p=2*t0%pr;q=(2*t0-1)%pr;c=(1-u0*w0)%pr
early=[t0,p,q,c];assert early==[28,56,55,15] and len(set(early))==4
assert t0 and u0 and w0 not in (0,1,2) and all(dval(x,pr)for x in early)
N=flint.nmod_poly([evalN(n,t0,w0,pr)for n in Ns],pr);assert N.degree()==4
N*=pow(int(N[4]),-1,pr);assert aslist(N)==[9,26,56,1,1]
fac=N.factor()[1];assert len(fac)==4 and all(f.degree()==m==1 for f,m in fac)
roots=sorted(linr(f,pr)for f,m in fac)
x=flint.nmod_poly([0,1],pr);prod=flint.nmod_poly([1],pr)
for a in roots:prod*=x-a
assert prod==N and roots==[48,50,54,60]
assert len(set(roots+early))==8 and all(dval(x,pr)for x in roots)
opts=[]
for a,b in itertools.combinations(roots,2):
    if fresh_test(t0,a,b,pr):continue
    for e in roots:
        if e in (a,b):continue
        opts.append((a,b,e,shared_square(pr,t0,a,b,c,e)))
assert opts==[(48,50,54,16),(48,50,60,40)]
print('shared-half good place71 t=28,w=61; early labels',early,'N',aslist(N))
print('all qualifying fresh-pair/silent assignments and exact square determinant',opts)
print('one-fresh one-repeat shared-half and no-cross equal-scale zero-pool charts excluded')
