#!/usr/bin/env python3
"""The original six-row zero-pooled vertical quadratic prefix."""
import sympy as S
Q=S.Rational
Y=S.symbols("Y")
r,u=Q(4,3),Q(3,5)
z=-r*u*(r+u)/(r*r-4*r*u+u*u)
assert z==Q(348,239) and len({0,1,r,u,z})==5
P=lambda f:S.Poly(f,Y,domain=S.QQ)
J=lambda p:p.integrate()
def fit(xs,vs):return P(S.interpolate(list(zip(xs,vs)),Y))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def taps(xs,ms):
    return [dot(P(S.prod((Y-s)/(x-s) for s in xs if s!=x)).all_coeffs()[::-1],ms)/x
            for x in xs]
la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1))
hu=u**3*(2*r-u)/(36*(r-1)*(2*u-r))
D=r*r*u+4*r*r*z+r*u*u-13*r*u*z+4*u*u*z
assert D
hz=-z**3*(2*r-u)*(10*r*u-5*r*z-5*u*z+3*z*z)/(36*(r-1)*D)
assert hz==Q(431735760,3262808641) and hr*hu*hz
ys=[Q(0),Q(1),r,Q(1),u,z]
gs=[Q(0),Q(1,6),Q(0),Q(1,6),Q(0),Q(0)]
hs=[Q(0),Q(0),hr,Q(0),hu,hz]
ar=[6*hr,r/2-6*hr/r]
au=taps([Q(1),r,u],[u*u/2,u**3/3,u**4/4+la*hu])
A=[[Q(0)],[Q(1,2),Q(1,2)],[r-sum(ar),*ar],
   [Q(1,2),Q(3,10),Q(0),Q(1,5)],
   [u-sum(au),2*au[0]/3,au[1],au[0]/3,au[2]]]
def scalar_raw(i,j):return dot(A[i],[x**j for x in ys])
def sratio(i,j):
    low=Q(9,5) if j==4 else 2
    return (scalar_raw(i,j)-ys[i]**(j+1)/(j+1)-low*gs[i])/hs[i]
def mratio(i,j):
    return dot(A[i],[h*x**j for x,h in zip(ys,hs)])/hs[i]
P4=fit([r,u],[sratio(i,4) for i in (2,4)])
H0=fit([r,u],[mratio(i,0) for i in (2,4)])
az=taps([Q(1),r,u,z],[z*z/2,z**3/3,z**4/4+la*hz,z**5/5+hz*P4.eval(z)])
A.append([z-sum(az),2*az[0]/3,az[1],az[0]/3,az[2],az[3]])
C2=fit([r,u,z],[sratio(i,5) for i in (2,4,5)])
R2=fit([r,u,z],[mratio(i,1) for i in (2,4,5)])
assert abs(ys[1]-ys[2])>Q(1,10) and all(
    abs(s-t)>Q(1,10) for s in set(ys) for t in set(ys) if s!=t)
assert A[1]!=A[3] and A[3][-1]==Q(1,5)
# Two actual shares cancel the scalar mass and make a nonzero vertical G.
local_w=[Q(2),Q(1,2),Q(3),-Q(1,2),-Q(4),Q(5)]
assert all(local_w) and local_w[1]+local_w[3]==0
assert gs[1]==gs[3]==Q(1,6) and hs[1]==hs[3]==0

def raw_check(weights,eta):
    assert len(weights)==6 and all(weights)
    M=[[eta*weights[i]*v/weights[j] for j,v in enumerate(row)]for i,row in enumerate(A)]
    if eta==1 and all(isinstance(w,Q) for w in weights):
        zero=lambda x:x==0
    else:
        zero=lambda x:x.contains(0)
    chk=0
    for i,x in enumerate(ys):
        w,g,h=weights[i],gs[i],hs[i]
        targets=[x,x*x/2,x**3/3+g,x**4/4+3*g/2+la*h,
                 x**5/5+Q(9,5)*g+P4.eval(x)*h,x**6/6+2*g+C2.eval(x)*h,
                 g/2+h,H0.eval(x)*h,R2.eval(x)*h]
        inp=[[b*t**j for b,t in zip(weights,ys)]for j in range(6)]+[
             [b*g for b,g in zip(weights,gs)],[b*h for b,h in zip(weights,hs)],
             [b*h*t for b,h,t in zip(weights,hs,ys)]]
        for v,k in zip(inp,targets):
            assert zero(dot(M[i],v)-eta*w*k)
            chk+=1
    assert chk==54
raw_check(local_w,Q(1))
print("Exact rational six with nonzero opposite physical shares and true zero pooled scalar/marked mass.")
print("All 54 original weighted low comparisons pass on literal causal rows.")

from flint import arb, ctx
ctx.dps=140
def ab(t):
    p,q=S.fraction(t)
    return arb(int(p))/int(q)
def val(p,x):
    s=arb(0)
    for a in p.all_coeffs():
        s=s*x+ab(a)
    return s
def nz(x):
    assert x<0 or x>0
    return x
eta=Q(1,3)
known=[eta*t for t in (r,u,z)]
amp=[hr,hu,hz]
L=P(S.prod(Y-x for x in known))
def mu(p):return (P(Y*(1-Y))*p).integrate().eval(1)
jac=[P(S.jacobi(i,1,1,2*Y-1)).monic() for i in range(9)]
norm=[mu(j*j)for j in jac]
assert all(q>0 for q in norm)
assert all(mu(j*P(Y**k))==0 for i,j in enumerate(jac)for k in range(i))
d=[x/(h*L.diff().eval(x))for x,h in zip(known,amp)]
T0=sum((j.mul_ground(dot(d,[j.eval(x)for x in known])/norm[i])for i,j in enumerate(jac[:3])),P(0))
gamma=Q(10**12)
T=T0-jac[3].mul_ground(mu(T0*L)/norm[3])+jac[8].mul_ground(gamma)
assert T.degree()==8 and T.LC()==gamma
assert mu(T*L)==0
assert all(mu(T*P(Y**i))==dot(d,[x**i for x in known])for i in range(3))
print("Degree-eight density: three exact signed h contacts and exact scalar hull integral zero.")
roots=T.intervals(eps=Q(1,10**70))
assert len(roots)==8 and all(m==1 for (a,b),m in roots)
AB=[ab((a+b)/2)+arb(0,ab((b-a)/2).upper()) for (a,b),_ in roots]
for (a,b),_ in roots:
    assert 0<a<b<1 and T.eval(a)*T.eval(b)<0
aa,bb=AB[:2]
# The actual three-copy old bank takes reflected roots aa,bb and 1.
ratio=(1-bb)/(1-aa)
assert arb(".90")<ratio<arb(".99")
for f in (ratio,ratio+1,ratio-1,3*ratio-2,16*ratio-5,
          5*ratio**2-5*ratio+1,32*ratio**2-32*ratio+7):
    nz(f)
act=[ab(Q(0)),ab(Q(1)),*[ab(x) for x in known],*AB]
label=act+[ab(eta)]
assert all(abs(x-y)>arb(".005")for i,x in enumerate(label)for y in label[:i])
Omega=P(Y*(Y-1))*L*T.mul_ground(1/gamma)
assert Omega.degree()==13 and Omega.LC()==1 and Omega.integrate().eval(1)==0
Iq=P(sum(sum(Omega.nth(k)/Q(k-j)for k in range(j+1,14))*Y**j for j in range(13)))
for x,h in zip(known,amp):
 assert Iq.eval(x)*h==-x/gamma
mass=[nz(val(Iq,x))/nz(val(Omega.diff(),x)) for x in act]
assert all(abs(w)>arb("1e-17")for w in mass)
assert all(w>0 for i,w in enumerate(mass)if i not in (2,3,4))
print("Eight simple real filler roots; every active mass is live, all fourteen numerical sites separated.")
# Actual scalar rule, including both individual repeated masses at eta.
phi=[act[0],ab(eta),act[2],ab(eta),act[3],act[4]]
rw=[mass[0],ab(Q(1,2)),mass[2],-ab(Q(1,2)),mass[3],mass[4]]
assert rw[1]+rw[3]==arb(0)
for j in range(14):
    assert (sum((w*x**j for x,w in zip(act,mass)),arb(0))
            +rw[1]*phi[1]**j+rw[3]*phi[3]**j-ab(Q(1,j+1))).contains(0)
err=-P(Y*Omega.as_expr()).integrate().eval(1)
assert err!=0
assert (sum((w*x**14 for x,w in zip(act,mass)),arb(0))-ab(Q(1,15)+err)).contains(0)
print("Actual opposite pair shares, degree-thirteen ordinary scalar quadrature, strict degree-fourteen scalar failure.")
# Verify the weighted H law on the actual nine nonzero proper sites,
# and the actual six scalar/marked comparisons after the signed transpose.
assert len(act)==13
proper_ix=[2,3,4,*range(7,13)]
mark=[rw[0]*0,rw[1]*0,mass[2]*ab(hr),rw[3]*0,mass[3]*ab(hu),mass[4]*ab(hz)]
fsize=ab(gamma)
for i in proper_ix:
    x=act[i]
    ih=nz(val(Iq,x))
    h=-x/(fsize*ih)
    B=(x-1)*(x-aa)*(x-bb)
    Lp=arb(1)
    for j in proper_ix:
        if i!=j:Lp*=x-act[j]
    q=mass[i]*h*B*Lp+1/fsize
    assert q.contains(0)
assert mark[1]+mark[3]==arb(0)
Araw=[[ab(eta)*rw[i]*ab(v)/rw[j]for j,v in enumerate(row)]for i,row in enumerate(A)]
ct=0
for i,y in enumerate(ys):
    g,h=gs[i],hs[i]
    ts=[y,y*y/2,y**3/3+g,y**4/4+3*g/2+la*h,
        y**5/5+Q(9,5)*g+P4.eval(y)*h,y**6/6+2*g+C2.eval(y)*h,
        g/2+h,H0.eval(y)*h,R2.eval(y)*h]
    ip=[[t**j for t in ys]for j in range(6)]+[gs,hs,[h*t for h,t in zip(hs,ys)]]
    for p,t in zip(ip,ts):
        assert (dot(Araw[i],[w*ab(x)for w,x in zip(rw,p)])-ab(eta*t)*rw[i]).contains(0)
        ct+=1
assert ct==54
print("True pooled H numerator proportional to X-eta; literal weighted ingress replayed on attached masses.")
