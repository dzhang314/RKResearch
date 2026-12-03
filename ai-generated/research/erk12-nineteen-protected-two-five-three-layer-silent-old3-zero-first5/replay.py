#!/usr/bin/env python3
"""Exact literal three-layer silent/old3-zero/first-clean5 exit."""
import sympy as s
import flint

X,Y,u,y,W,k,t=s.symbols("X Y u y W k t")
R=s.Rational
D=(10*X*X-12*X+3)/4
D1=-3
D2=R(5,2)
rho1=R(1,2)-X/3
rho2=R(1,4)-X*X/2
mark1=-(X-R(1,2))*(X-R(1,4))


def eq(a,b):
    assert s.cancel(a-b)==0


def modrat(f,h,x):
    a,b=s.fraction(s.cancel(f))
    assert s.degree(s.gcd(b,h),x)==0
    return s.rem(a*s.invert(b,h,x),h,x)


# Physical2 clock before it is determined, and actual physical4 from the
# clean5 three scalar moments with only those two nonzero donor clocks.
beta=(4*u-3)/(6*u-4)
d_beta=beta**2-R(3,2)*u*beta
mark_n=-u*u*(3*beta-2)+2*(2-3*u)*d_beta
eq(mark_n,3*(2*u-1)*(6*u*u-8*u+3)/(2*(3*u-2)))
assert s.discriminant(6*u*u-8*u+3,u)==-8
assert beta.subs(u,R(1,2))==1
assert D.subs(X,R(1,2))==-R(1,8)


def dot(row,vec):
    return sum(a*b for a,b in zip(row,vec))


def powv(cs,j):
    return [c**j for c in cs]


def rhs(x,d):
    return s.Matrix([x,x*x/2+d,x**3/3+rho1.subs(X,x)*d,
                     x**4/4+rho2.subs(X,x)*d,
                     (x-R(1,2))*d/2,mark1.subs(X,x)*d])


def mat(cs,ds):
    return s.Matrix([powv(cs,k) for k in range(4)]+[ds,[x*d for x,d in zip(cs,ds)]])


def zrow(cs,ds):
    return [x*x*d-D2*x**4 for x,d in zip(cs,ds)]


def zread(cs,ds,row,x):
    return dot(row,zrow(cs,ds))+D2*x**5/5


cs=[R(0),R(1,2),R(0),R(1),R(1)]
ds=[R(0),-R(1,8),R(3,4),R(1,4),R(0)]
rows=[[], [R(1,2)],[-R(3,2),R(3,2)],
      [-R(5,6),R(3,2),R(1,3)],[R(1,9),R(2,3),R(1,18),R(1,6)]]
for i in range(1,5):
    assert mat(cs[:i],ds[:i])*s.Matrix(rows[i])==rhs(cs[i],ds[i])

q=R(3,4)
rr=rhs(q,0)
assert rr[3]-3*rr[2]/2+rr[1]/2==R(9,1024)
rr=rhs(X,D)
eq(rr[3]-3*rr[2]/2+rr[1]/2,-X*(X-1)*(2*X-1)*(4*X-3)/8)
M=mat(cs,ds)
assert M.rank()==5
raw6=list(M.gauss_jordan_solve(rhs(q,D.subs(X,q)))[0])
assert raw6==[R(55,128),R(9,32),-R(1,128),R(15,128),-R(9,128)]
rows.append(raw6)
cs.append(q)
ds.append(D.subs(X,q))

B3=s.interpolate([(cs[j],zread(cs[:j],ds[:j],rows[j],cs[j])/ds[j])
                  for j in [1,2,3,5]],X)
eq(B3,(8*X**3+2*X-3)/8)
M=mat(cs,ds)
assert M.det()!=0
raw7=list(M.inv()*rhs(X,D))
eq(zread(cs,ds,raw7,X)-D*B3,-X*(X-1)*(2*X-1)*(4*X-3)**2/16)

clean7=list(M.inv()*rhs(q,0))
assert clean7[4]==-R(27,512)
assert zread(cs,ds,clean7,q)==0
cs.append(q)
ds.append(R(0))
rows.append(clean7)

M=mat(cs,ds).col_join(s.Matrix([zrow(cs,ds)]))
assert M.det()==R(81,2097152)
raw8=list(M.inv()*rhs(X,D).col_join(s.Matrix([D*B3-D2*X**5/5])))
W8=s.factor(dot(raw8,powv(cs,4))-X**5/5)
eq(W8,-(32*X**5+360*X**4-670*X**3+315*X**2-5*X-15)/160)

W0=[dot(rows[j],powv(cs[:j],4))-cs[j]**5/5 for j in range(7)]
R5=[dot(rows[j],powv(cs[:j],5))-cs[j]**6/6 for j in range(7)]
T0=[dot(rows[j],[c**3*d for c,d in zip(cs[:j],ds[:j])])-D1*W0[j]-D2*R5[j]
    for j in range(7)]
Aw=[dot(rows[j],W0[:j]) for j in range(7)]
assert (W0[4],W0[6])==(R(1,120),R(153,20480))
Sf,Tf,Lf=[s.interpolate([(cs[j],v[j]/W0[j]) for j in [4,6]],X)
          for v in (R5,T0,Aw)]
eq(Sf,5*X/17+R(75,34))
eq(Tf,R(27,34)-5*X/17)
eq(Lf,11*X/17-R(45,17))

# Original clean9, keeping actual repeated raw/clean reads separate.
theta=R(1,2)
labels=[0,theta,q,1,u]
J=lambda a:s.integrate(s.expand(a),Y).subs(Y,y)
tap={}
for h in labels:
    L=s.prod(Y-j for j in labels if j!=h)
    tap[h]=s.factor((J(L)+W)/L.subs(Y,h))
G=s.interpolate([(0,W0[2]/ds[2]),(q,(W0[5]-W0[6])/ds[5]),
                 (1,(W0[3]-W0[4])/ds[3])],X)
hh=lambda x:x*(x-1)*(x-q)
da=tap[theta]*ds[1]
du=tap[u]*D.subs(X,u)
g5=s.factor(J(s.prod(Y-j for j in labels))+(Sf.subs(X,y)-sum(labels))*W)
gT=s.factor((Tf+D1+D2*Sf).subs(X,y)*W-
            ((1+q)*D2*W+da*hh(theta)+du*hh(u)))
gL=s.factor(Lf.subs(X,y)*W-
            (sum(tap[j]*v for j,v in [(theta,W0[1]),(q,W0[6]),(1,W0[4]),(u,W8.subs(X,u))])
             +s.Poly(G,X).nth(2)*D2*W-da*G.subs(X,theta)-du*G.subs(X,u)))


def linres(f,g):
    return s.factor(f.subs(W,0)*s.diff(g,W)-g.subs(W,0)*s.diff(f,W))


cut=y*y*(y-1)*(4*y-3)
q1=88*y*y-71*y-9
F=-584*u*y*y+856*u*y-288*u+120*y**3-96*y*y+15*y-27
eq(linres(g5,gT),cut*F/6528)
eq(linres(g5,gL),cut*(y-u)*q1/3264)
coef=s.Poly(F,u).nth(1)
assert s.degree(s.gcd(coef,q1),y)==0
ur=(20*y-3)/68
assert s.rem(F.subs(u,ur),q1,y)==0
off_num=s.fraction(s.factor(linres(gT,gL).subs(u,ur)))[0]
assert s.degree(s.gcd(off_num,q1),y)==0
eq(F.subs(y,u),-(4*u-3)*(116*u*u-103*u-9))
H=116*u*u-103*u-9
wcoef=s.diff(g5,W).subs(y,u)
assert s.degree(s.gcd(s.fraction(s.factor(wcoef))[0],H),u)==0
old_w=modrat(-g5.subs({W:0,y:u})/wcoef,H,u)
eq(old_w,221*(242185*u+169947)/10863836160)

# Literal clean10: extra actual clean9 tap k at the same scalar clock u.
ct=D.subs(X,u)*hh(u)
cl=old_w-W8.subs(X,u)+D.subs(X,u)*G.subs(X,u)
no_k=s.expand(ct*(gL-k*cl)+cl*(gT+k*ct))
assert not no_k.has(k)
res=s.fraction(s.factor(linres(g5,no_k)))[0]
mixed=s.cancel(s.rem(res,H,u)/cut)
num,den=s.fraction(mixed)
assert den.is_number and s.degree(num,u)==1
A=s.Poly(num,u).nth(1)
B=s.Poly(num,u).nth(0)
H_y=H.subs(u,y)
G4=26726680*y**4-45965205*y**3+16339997*y*y+2979873*y+73143
proj=s.resultant(num,H,u)
assert not s.cancel(proj/(H_y*G4)).free_symbols
assert s.rem(num.subs(u,y),H_y,y)==0
opposite=s.rem(num.subs(u,R(103,116)-y),H_y,y)
assert s.degree(s.gcd(opposite,H_y),y)==0

actual_u=modrat(-B/A,G4,y)
old_w_mod=modrat(old_w.subs(u,actual_u),G4,y)


def at_u(f):
    n,d=s.fraction(s.cancel(f))
    def evalpoly(p):
        w=0
        for c in s.Poly(p,u).all_coeffs():
            w=s.rem(w*actual_u+c,G4,y)
        return w
    return modrat(evalpoly(n)/evalpoly(d),G4,y)


new_w=modrat(-at_u(g5.subs(W,0))/at_u(s.diff(g5,W)),G4,y)

# Original marker after the exact row-height normalization. Here t is the
# original first nonzero clean clock, not physical c3 (which is zero).
D5=lambda a:132*a**5-330*a**4+300*a**3-120*a*a+20*a-1
Wp,Wq=W0[4],W0[6]
vq=(q-1)*Wq
assert vq!=0
gq=Wp*q*D5(t*q)-Wq*D5(t)
masks=[]
for X0,Wj in [(actual_u,old_w_mod),(y,new_w)]:
    f=vq*(Wp*X0*D5(t*X0)-Wj*D5(t))-Wj*(X0-1)*gq
    fp=s.Poly(sum(modrat(a,G4,y)*t**i[0] for i,a in s.Poly(f,t).terms()),t,y)
    dd,pp=fp.clear_denoms(convert=True)
    masks.append(pp.primitive()[1])
    assert pp.degree(t)==5 and pp.degree(y)<4

prime=19
ff=flint.nmod_poly(list(map(int,reversed(s.Poly(G4,y).all_coeffs()))),prime)
_, fac=ff.factor()
assert ff.degree()==4 and len(fac)==1 and fac[0][0].degree()==4 and fac[0][1]==1
K=flint.fq_default_ctx(
    modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,ff.coeffs()))),
    var="X",fq_type="FQ_NMOD",check_modulus=False,
)
C=flint.fq_default_poly_ctx(K)
xx=K.gen()
two=[]
for f in masks:
    vs=[K.zero()]*6
    for (i,j),c in f.terms():vs[i]+=K(int(c)%prime)*xx**j
    two.append(C(vs))
assert two[0].degree()==two[1].degree()==5 and two[0].gcd(two[1]).degree()==0
print("literal raw6/clean7; true clean9 repeat and quartic clean10; exact marker gcd 1 mod19")
