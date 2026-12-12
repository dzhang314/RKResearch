from pathlib import Path
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales","7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"]]
for name,d in pins:
    assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
src=f.read_text().split('\nfrom pathlib import Path',1)[0]
i=src.index('    b=s.rem(VT*VT-VT*s.R0,T)',src.index('class Chart:'))
j=src.index('\n def quo',i)
src=src[:i]+'    self.hsafe=zz\n    return\n'+src[j:]
old='    assert A!=K.zero and t!=K.zero and r not in (f0(0),f0(2))\n    kappa=s.H0(r)/(3*A*s.f(r))'
assert src.count(old)==1
src=src.replace(old,'    assert A!=K.zero and t==K.zero and r==f0(2)\n    kappa=-one/3')
old='        L=s.rem((AA+BB*VT)*s.inv2(K0+K1*VT,T),T)'
assert src.count(old)==1
src=src.replace(old,'        Ks=s.rem(-x*(x-2)**2*(VT-s.f(x))/(6*Q(f0(2))),T)\n        L=s.rem((AA+BB*VT)*s.inv2(Ks,T),T)')
S={}
exec(compile(src,str(f),'exec'),S)
K=S['GF'](47)
C=S['Chart'](K,K.zero,K(2))
x=C.x
assert C.Q==x*x-2*x-1 and C.T==x*x-2*x-K.one/3
assert C.hsafe==(x-1)/4 and C.VT==-3*x and C.WT==2*(x+1)/3
assert C.R2+C.scalar_quad_interpolant(K.zero,K.zero,(x-2)*C.wh(x)*C.inv2(C.f(x),C.Q))==C.R.zero
assert C.rem(C.WT-C.W(x,C.VT),C.T)==C.R.zero
assert C.rem(C.K0+C.K1*C.VT,C.T)==C.R.zero
Ks=C.rem(-x*(x-2)**2*(C.VT-C.f(x))/(6*C.Q(K(2))),C.T)
assert Ks==C.R(-4*K.one/81)
d5=S['det'](C.old_data_scalar(lambda x,v,w:C.bb(x,v)),K.one)
fit=C.fit0(lambda x,v,w:w)
assert d5!=K.zero and fit==[K.zero,K(4),-K(14)/3,-K(7)/12,K(5)/4]
assert C.ell[2]==K(3)/2
print('true first-five determinant, W fit, and original E-scaled three calibrations',d5,fit,C.ell,flush=True)
reb=C.rem(C.db(x,C.VT),C.T)
weighted=list(map(list,zip(C.coe2(reb),C.coe2(C.rem(reb*x,C.T)))))
wd=S['det'](weighted,K.one)
assert wd!=K.zero and S['pgcd'](reb,C.T)==C.R.one
A1=C.rem(C.VT*C.R1-3*x*C.WT/2,C.T)
B=C.rem(C.VT*C.VT-C.VT*C.R0,C.T)
assert A1==-2*x-2*K.one/3 and B==8*x
sm=list(map(list,zip(C.coe2(A1),C.coe2(Ks))))
sd=S['det'](sm,K.one)
pars=S['solve'](sm,C.coe2(B),K.one)
assert sd==-8*K.one/81 and pars==[K(-4),K(54)]
print('old weighted-moment determinant, exact square column scale, k and E*u residues',wd,sd,pars,flush=True)
drows=[]
for i in range(3):
    cc=C.EE[i]+C.FF[i]*C.VT
    if i==2:
        cc+=C.WT-C.W(x,C.VT)
    cs=C.coe2(C.rem(cc,C.T))
    drows.append([C.BB[i],*map(C.R,cs),C.AA[i]])
g1=C.K1-(x-2)**2*C.D/12
g0=C.K0+(x-2)**2*C.N/12
Ep=K.zero
rW=[Ep*s for s in drows[2]]
rW[0]-=C.ell[2]*g1
rW[-1]-=C.ell[2]*g0
Drows=[[u-(C.ell[i]/C.ell[2])*v for u,v in zip(drows[i],drows[2])]for i in range(2)]
Drows.append(rW)
Drows.append([(x-2)*C.D,*map(C.R,C.coe2(12*reb)),-(x-2)*C.N])
rs=[[C.quo(a[0],x-2),*a[1:-1],C.quo(a[-1],x-2)]for a in Drows]
P=S['det'](rs,C.R.one)
F10=C.quo(P,(x-1)*C.Q*C.T)
print('original common-pole-cancelled tenth augmented determinant and its old-deflated quotient',P,F10,flush=True)
if F10==C.R.zero or F10.degree()<2:
    print('the true degree cap is still two; integrality is unpaid',flush=True)
else:
    print('true degree-two leader paid',flush=True)
