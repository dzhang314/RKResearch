from spectral import *
seed=['.6525237528064972','.058487244049214196','.8930316932457208','.5262123345476643','.3667614062590599','2.317564194271573','-4.2500214362747775','.149191601520563']
box,crep=certall(seed);sc,mu,a,b,r9,beta,lam,r10=box
cs0=[Z,sc,mu,O];m4=hull0(cs0);nu=lambda j:sum((co/(i+j+1)for i,co in enumerate(m4.coeffs())),Z)
pm=P(sole(M([[nu(i+j)for j in range(5)]for i in range(5)]),[-nu(i+5)for i in range(5)])+[O])
first=[(1-u)*sc,u*sc,sc,sc*a,sc*b]
qm=fit0(first[:2],[pm(x)/nz(oldmark[j+2]*sc**4)for j,x in enumerate(first[:2])]);T=pm*m4
HT=P([sum((T[j]/(j-i)for j in range(i+1,10)),Z)for i in range(9)])
cv=lambda z:z*HT(sc)/nz(sc*HT(z));om=lambda z:HT(z)/nz(T.derivative()(z))
def rb(p,c):
 v=bracket(p,c,'.0000005',550);assert v.rad()<A('1e-86');return v
zz=[rb(pm,z)for z in ('.18336968','.34224964','.49541501','.81502464','.94116074')]
for t in cs0:nz(pm(t))
nz(pm(-qm[0]/nz(qm[1])))
fp=lambda t:pm(t)/nz(qm(t))
B6=hull0(first+[r9]);five=[first[i]for i in (0,1,3,4)]+[r9]
ins=[X*(X-sc)*fit0(five,[-fp(t)*t**j/nz(t)for t in five])for j in range(3)]
intp=[p.integral()for p in ins];cl=[(X-sc)*X**j for j in range(3)]
outs=[fit0(zz,[qm(t)**2/nz(B6(t))*(jp(t)-cv(t)*jp(sc))for t in zz])for jp in intp]
er=[]
for p,q in zip(ins,cl):
 r,rem=divmod(p*qm+pm*q,B6);assert all(0 in t and abs(t)<A('1e-120')for t in rem.coeffs());er.append(r)
nz(M([[k[i]for i in range(3)]for k in er]).det())
r0=[k(r10)for k in er];g=sum((outs[i]*(r0[(i+1)%3]*er[(i+2)%3]-r0[(i+2)%3]*er[(i+1)%3])for i in range(3)),P([]))
gp,rem=divmod(g,(X-r10)**2);assert all(0 in t and abs(t)<A('1e-85')for t in rem.coeffs())
r11=rb(gp,'.345682254');f7=fp(sc*a)/sc**4;eg=EE(a,f7);wd=WW(a,f7,B);al=wd[0]/nz(eg[0]);BB=[p+(al*e-w)/nz(f7*K3(a))*K3 for p,e,w in zip(B,eg,wd)]
