from hashlib import sha256
from pathlib import Path
base=Path(__file__).resolve().parent.parent
source,old,comp,sym=(base/n for n in (
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-original-donor-compensation',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-true-tenth-selector',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-compensated-tenth-selector',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection',
))
def check(path,digest):
    assert sha256(path.read_bytes()).hexdigest()==digest,path
check(source/'SHA256SUMS','ec5c0b335fce5ca2042724435badacb797874bcef34d9691c2f7b48e2ab3987c')
check(old/'SHA256SUMS','1c3870400db793fe694d35eec3a60424a4d5e0ef5de6800e6cb7dbec598d2fd6')
check(old/'replay.py','1972c91595aa7f71c94627700b321b15cb0917d7ee1d516ca33a581614e9bf2c')
check(comp/'SHA256SUMS','d165b6a928f48fc4e45236059f5ded47a630bf9e98ab8634009bf9a856b633c7')
check(comp/'OBSERVED.txt','cc81a538d16fd8e4ef44f1cce203a58fb134f4656fc07d58b444b5d91f549553')
check(comp/'RECEIPT.sha256','6075cdd60bb1dc79b1f548f7d4dd817b8a6326512f12a848520a83d2884c6903')
check(sym/'SHA256SUMS','119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2')
check(sym/'replay.py','6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791')
canonical=(sym/'replay.py').read_text()
start=canonical.index(" @staticmethod\n def bb(")
end=canonical.index(" def H0(",start)
raw_functions="class Chart:\n"+canonical[start:end]
assert "def gg(" in raw_functions and "def db(" in raw_functions and "def W(" in raw_functions
assert "K0=(x-2)*s.W(x,f0(0))" in canonical
assert "coeff=lambda u,v,w:s.EE[i](u)+s.FF[i](u)*v+(w-s.W(u,v)" in canonical
prior=(old/'replay.py').read_text()
fence='\nlplus=R(Q2*inv('
assert prior.count(fence)==1
prefix=prior.split(fence,1)[0]
assert prefix.rstrip().endswith("chi=R(1-3*j*inv(2*pi,'late product 2pi'))")
body=r'''XP.__truediv__ = lambda self,den: self*inv(den,'original rational scalar')
assert R(2*zeta-c(2,3)*chi-3*e+c(3,2)*j+c(14,3))==U(0)
T=X**2-X*R(2+xi*pi)+pi
S0=(X-1)*Q
Zs=(X-2)*zeta+R(c(1,4)*gamma)
Jpoly=3*X**2-15*X+20
DP=Chart.d5(X*R(t))
P=DP*R(-4*inv(3*A,'marker 3A'))
m=XP(c(1,3))+(X-2)*R((A+4*B)*inv(3*A,'marker 3A'))+(X-1)*(X-2)*kap
N=(12*P+X**3*Jpoly).exact(X-2)

def inv2(a,b,name):
    a=a.qr(b)[1]
    assert b.degree()==2 and b[2]==U(1)
    v,w=a[0],a[1]
    d=R(v*v-b[1]*v*w+b[0]*w*w)
    out=(XP(R(v-b[1]*w))-X*w)*inv(d,name)
    assert (a*out).qr(b)[1]==XP(1)
    return out

inv(Q.eval(1),'Q(1)')
VT=((Chart.f(X)*Zs+X*S0)*inv2(Zs,T,'old safe Z* norm')).qr(T)[1]
WT=(P-m*VT).qr(T)[1]
assert (WT-Chart.W(X,VT)).qr(T)[1]==XP(0)
Delta=Chart.db(X,VT).qr(T)[1]
inv2(Delta,T,'old rebate Delta norm')
dn=(Delta*(1-X*xi)*R(c(2,15)*pi)).qr(T)[1]
idin=inv2(dn,T,'compensated old denominator norm')

def addprod(cfs,fs):
    return sum(f*a for a,f in zip(cfs,fs))
def solve(M,b,name):
    n=len(b)
    original=[row[:] for row in M]
    vals=b[:]
    Tm=[list(row)+[v] for row,v in zip(M,b)]
    assert len(Tm)==n and all(len(row)==n+1 for row in Tm)
    det=U(1)
    for j in range(n):
        k=next((i for i in range(j,n) if Tm[i][j]!=U(0)),None)
        if k is None:
            print('OPEN failed original solve',name,flush=True)
            raise SystemExit(0)
        if k!=j:
            Tm[j],Tm[k]=Tm[k],Tm[j]
            det=-det
        q=Tm[j][j]
        det=R(det*q)
        Tm[j]=[R(v*inv(q,name)) for v in Tm[j]]
        for k in range(n):
            if k!=j:
                d=Tm[k][j]
                Tm[k]=[R(x-d*y) for x,y in zip(Tm[k],Tm[j])]
    result=[row[n] for row in Tm]
    assert [R(addprod(a,result)) for a in original]==vals
    return result,det

def c2(q,mod):
    a=q.qr(mod)[1]
    return [a[0],a[1]]
def small_interp(y,z,F):
    line=XP(y)+(X-1)*R(z-y)
    fac=(X-1)*(X-2)
    return line+fac*((F-line)*inv2(fac,Q,'harmonic literal separations')).qr(Q)[1]
oldrows=[(U(1),U(1),U(0)),(U(2),U(-4),U(0)),(U(2),U(0),c(-4,3))]
M0=[[R(z) for z in Chart.bb(xx,vv)] for xx,vv,_ in oldrows]
M0+=list(map(list,zip(*[c2(f,Q) for f in Chart.bb(X,Chart.f(X))])))
def fit(fun):
    rhs=[R(fun(*a)) for a in oldrows]
    rhs+=c2(fun(X,Chart.f(X),Chart.wh(X)),Q)
    return solve(M0,rhs,'old five-column fit')[0]
drv = fit(lambda x,v,w:(x-1)*v)
def Dt(x,v):
    return (x-1)*v-addprod(drv,Chart.bb(x,v))

K0=(X-2)*Chart.W(X,XP(0))
Gs=small_interp(U(0),U(0),(X-2)*Chart.wh(X)*inv2(Chart.f(X),Q,'old Q norm of f'))
K1=(X-2)*(Chart.W(X,XP(1))-Chart.W(X,XP(0)))-Gs
KV=(14-3*X**2-3*X)*c(1,12)+((X-1)*((3*X-7)*Q2+Q)).exact(X-2)*inv(3*Q2,'KV 3Q2')
assert K1==(X-2)*KV and (K0+K1*VT).qr(T)[1]==XP(0)
Astar=-KV+(X-2)*D*c(1,12)
assert Astar.eval(1)==P.eval(1)

oldfun=[lambda x,v,w:x**5,lambda x,v,w:x*x*v,lambda x,v,w:w]
st=[X**6*c(1,6),XP(0),XP(0)]
targets=[lambda x,v:x**5,lambda x,v:x*x*v,Chart.W]
L0=[-1,3,0]
AA,BB,EE,FF,lams=[],[],[],[],[]
for i,fun in enumerate(oldfun):
    fi=fit(fun)
    def v_raw(x,v,w):
        return addprod(fi,Chart.gg(x,v))-st[i].eval(x) - L0[i]*w
    # The actual polynomial target uses the same scalar primitive st[i].
    y,z=[R(v_raw(*a)) for a in oldrows[:2]]
    z=R(z*c(-1,4))
    VR=addprod(fi,Chart.gg(X,Chart.f(X)))-st[i]-L0[i]*Chart.wh(X)
    PL=small_interp(y,z,VR*inv2(Chart.f(X),Q,'harmonic f'))
    def bp(v):
        return addprod(fi,Chart.gg(X,v))-st[i]-L0[i]*Chart.W(X,v)-PL*v
    def ep(v):
        return targets[i](X,v)-addprod(fi,Chart.bb(X,v))-L0[i]*Dt(X,v)
    zero,one=XP(0),XP(1)
    a,b=bp(zero),bp(one)-bp(zero)
    ee,ff=ep(zero),ep(one)-ep(zero)
    cc0=((a+b*VT)*idin).qr(T)[1]
    assert cc0.degree()<=0
    AA.append(a);BB.append(b);EE.append(ee);FF.append(ff);lams.append(cc0[0])
i0=next((i for i,l in enumerate(lams) if l!=U(0)),None)
if i0 is None:
    print('OPEN all normalized calibrated lambdas vanish',flush=True)
    raise SystemExit(0)
l_inv=inv(lams[i0],'normalized lambda pivot')
print('paid original old norms and normalized row pivot',i0,tuple(cc(l) for l in lams),flush=True)
ids=[i for i in range(3) if i!=i0]
base_rows=[EE[i]+FF[i]*VT+(WT-Chart.W(X,VT) if i==2 else XP(0)) for i in range(3)]
late_rows=[c2(base_rows[i]-base_rows[i0]*R(lams[i]*l_inv),T) for i in ids]
late_rows.append(c2(12*Delta,T))
Delta_mat=[c2(Delta,T),c2(X*Delta,T)]

a=U([0,37,28,32,12,1,13,39,10,14,20,7,25])
b=U([29,22,5,22,3,30,36,43,15,14,31,37,28])
disc=R(b*b-4*a)
sqrt=power(disc,(47**13+1)//4)
assert R(sqrt*sqrt)==disc
roots=[R((-b+sqrt)*c(1,2)),R((-b-sqrt)*c(1,2))]
assert all(R(x*x+b*x+a)==U(0) for x in roots)
if roots[0]==roots[1]:
    print('same fixed residue with multiplicity two',flush=True)
for n,x10 in enumerate(roots):
    print('fixed tenth residue',n,cc(x10),flush=True)
    ast=Astar.eval(x10)
    px=P.eval(x10)
    assert px!=U(0)
    if ast==U(0):
        print('OPEN actual A_star head denominator vanishes',flush=True)
        continue
    v10=R(px*inv(ast,'actual tenth A_star'))
    w10=R(px-m.eval(x10)*v10)
    rhs=R((x10-2)*(N.eval(x10)-D.eval(x10)*v10)*c(1,12))
    m10,_=solve(Delta_mat,[rhs,R(rhs*x10)],'actual tenth old rebate moments')
    values=[R(EE[i].eval(x10)+FF[i].eval(x10)*v10
              +(w10-Chart.W(x10,v10) if i==2 else U(0))) for i in range(3)]
    col=[R(values[i]-lams[i]*l_inv*values[i0]) for i in ids]
    col.append(R(12*Chart.db(x10,v10)))
    a,b,c1=late_rows[0]+[col[0]]
    d,e,f=late_rows[1]+[col[1]]
    g,h,k=late_rows[2]+[col[2]]
    det=R(a*(e*k-f*h)-b*(d*k-f*g)+c1*(d*h-e*g))
    print('physical head and older moments',cc(v10),tuple(cc(z) for z in m10),
          'actual donor determinant',cc(det),'unit',det!=U(0),flush=True)
'''
env={'__file__':str(old/'replay.py')}
exec(compile(prefix+'\n'+raw_functions+'\n'+body,str(old/'replay.py')+' [paid prefix + donor gate]','exec'),env)
