#!/usr/bin/env python3
"""Original size-six orientation on the literal moving sixth row."""
import runpy, contextlib, io, sys, hashlib
from pathlib import Path
folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/"erk12-f3-heun-reverse-cofactor-order10"
for name,sha in {"reverse-xsing.py":"4c33f981842f6c324ecd3b9e39b66947d15a8d03f0af286f78a3b3f14431e6bf",
                 "reverse-cont5-native.py":"c5284cde781a2fcbfea3532d165c0a72032027261b7c8c661f7ed3c2ef601616"}.items():
    assert hashlib.sha256((folder/name).read_bytes()).hexdigest()==sha
with contextlib.redirect_stdout(io.StringIO()):
    w=runpy.run_path(str(folder/"reverse-cont5-native.py"))
globals().update({k:v for k,v in w.items()if not k.startswith("__")})
E.exquo=lambda u,v:u/v
E.quo=lambda u,v:u/v
s6=S.symbols("s6")
def ep(*cs):return S.Poly.from_dict({(i,):c for i,c in enumerate(cs)},s6,domain=E)
p0=ep(e0);p1=ep(e1);X=ep(e0,e1)
Xv=p1-X
J5p=((2*X-p1)*(66*X**4-132*X**3+84*X*X-18*X+p1)).mul_ground(e1/132)
DR=X-ep(Re)
x6old=list(T5[1:])
H5=prod(X-ep(v)for v in x6old)
Jp=(-(p1-X)**2*(2*X+p1)).mul_ground(e1/6)
Ktp=(-(p1-X)**2*(3*X*X+2*X+p1)).mul_ground(e1/12)
JJp=(-(p1-X)**3*(p1+X)).mul_ground(e1/12)
Ifp=[Xv-Xv*Xv.mul_ground(e1/2),Xv*Xv.mul_ground(3*e1/2)-Xv**3,Xv**3-Xv*Xv]
def lag(vs,ys):
    return sum(((prod((X-ep(u)).mul_ground(e1/(v-u))for u in vs if u!=v)).mul_ground(c)for v,c in zip(vs,ys)),p0)
def lagQ(vs,vals):
    return tuple(lag(vs,u)for u in zip(*vals))
def scal(t,e):return tuple(u.mul_ground(e)for u in t)
def add(a,b):return tuple(u+v for u,v in zip(a,b))
def productsum(rows,vals):
    z=(p0,p0)
    for y,v in zip(rows,vals):z=add(z,scal(v,y))
    return z
def epair(P):return (inj(P.rep.nth(0)),inj(P.rep.nth(1)))
def pval(P,u):
    a=e0
    for v in P.rep.to_list():a=a*u+v
    return a
Zval={t:[epair(p)for p in Zco[t]] for t in trees(5)}
def Zpair(t,v):
    return tuple(f5W(v)*fLag(T5[1:4],cs,v)for cs in zip(*Zval[t]))
Uc0=[inj(Uvec[i].rep.nth(0))/f5W(T5[i])for i in (1,2)]
Upline=lag(T5[1:3],Uc0)*J5p
Btargets=[(Jp*DR,p0),(Ktp*DR,p0),(JJp*DR+Upline,p0)]
for t5 in trees(5):
    oldp=fprof(t5)[:3]
    r0=((Xv**5).mul_ground(e1/5)-sum((f.mul_ground(c)for f,c in zip(Ifp,oldp)),p0))*DR
    V=lagQ(T5[1:4],Zval[t5])
    Btargets.append((r0+V[0]*J5p,V[1]*J5p))
BR=[productsum(row,[Btargets[j]for j in J])for row in N6]
Bqp=[[(inj(B8[i][k].rep.nth(0)),inj(B8[i][k].rep.nth(1)))for k in range(5)]+[(e0,e0)]for i in range(5)]
Bqp.append(V5free+[(e0,e0)])
assert len(Bqp)==6
P6=[]
indices=(0,7,11)
for t in [trees(6)[j]for j in indices]:
    p=fprof(t)
    src0=[p[i+3]-dotE(DF(u),p[:3])for i,u in enumerate(T5)]
    src1=[e0]*6
    if len(t)==1 and n(t[0])==5:
        src1=[e0]+[5*Zpair(t[0],u)[1]for u in T5[1:]]
    vals=[]
    for i in range(1,6):
        b0,b1=zip(*Bqp[i])
        assert dotE(b1,src1)==e0
        u=T5[i]
        e00=dotE(IF(u),p[:3])-(e1-u)**6/6+dotE(b0,src0)
        e01=dotE(b0,src1)+dotE(b1,src0)
        vals.append((e00/f5W(u),e01/f5W(u)))
    F0=lagQ(x6old,vals)
    Y0s=(sum((f.mul_ground(c)for f,c in zip(Ifp,p[:3])),p0)-(Xv**6).mul_ground(e1/6))*DR
    q0=Y0s+sum((a.mul_ground(c)for (a,b),c in zip(BR,src0)),p0)
    q1=sum((a.mul_ground(c)+b.mul_ground(d)for (a,b),c,d in zip(BR,src1,src0)),p0)
    q2=sum((b.mul_ground(c)for (a,b),c in zip(BR,src1)),p0)
    assert q2.is_zero
    eta0=(q0-J5p*F0[0]).exquo(H5)
    eta1=(q1-J5p*F0[1]).exquo(H5)
    assert max(eta0.degree(),eta1.degree())<=4
    P6.append((F0[0].rep.nth(4),F0[1].rep.nth(4),eta0,eta1))
print("Literal size-six columns",indices,"verified with exact affine q kernels.",flush=True)
def minor(I,J):
    a,b,c,d=P6[I]
    A,B,C,D=P6[J]
    return (C.mul_ground(a)-c.mul_ground(A),
           C.mul_ground(b)+D.mul_ground(a)-c.mul_ground(B)-d.mul_ground(A),
           D.mul_ground(b)-d.mul_ground(B))
HM=minor(0,1)
assert HM[1].is_zero and HM[2].is_zero and HM[0].degree()==3
def mpq(q,p):
    return int(q.numerator)*pow(int(q.denominator)%p,-1,p)%p
def hord(cs,root,p):
    a=0
    for q in cs:a=(a*root+q)%p
    return a
def ea(a,y,p):return hord([mpq(q,p)for q in a.to_list()],y,p)
def ee(a,y,z,p):return hord([ea(q,y,p)for q in a.rep.to_list()],z,p)
p,iy,iz=167,70,117
def P(z):return S.Poly(z,s6,modulus=p)
def evp(f):return S.Poly.from_list([ee(a,iy,iz,p)for a in f.rep.to_list()],s6,modulus=p)
xx=[mpq(af.convert(v).LC(),p)for v in ff.monic().all_coeffs()]
assert hord(xx,iy,p)==0
cv=[ea(z,iy,p)for z in G5.rep.to_list()]
assert hord(cv,iz,p)==0
g=evp(J5p)
h0=evp(H5)
f=evp(HM[0])
assert f.degree()==3
R0m=P((s6-1)*(s6-ee(Re,iy,iz,p)))
Q0=P((27720*s6**6-83160*s6**5+93030*s6**4-47460*s6**3+10689*s6*s6-819*s6+5)*pow(27720%p,-1,p))
q0=(Q0*h0).rem(g)
assert q0.gcd(g).degree()==0
R1=(R0m*q0.invert(g)).rem(g)
rc=R1.nth(4)
assert rc!=0
rdata=[]
for a,b,c,d in P6:
    pp0=(R1.mul_ground(ee(a,iy,iz,p))+evp(c).mul_ground(rc)).rem(f)
    pp1=(R1.mul_ground(ee(b,iy,iz,p))+evp(d).mul_ground(rc)).rem(f)
    rdata.append((pp0,pp1))
a,b=rdata[0];c,d=rdata[2]
g1=(a*d-b*c).rem(f)
res=f.resultant(g1)%p
assert g1.degree()==2 and res==71
assert f.all_coeffs()==[56,-59,71,36] and g1.all_coeffs()==[63,-38,69]
print("No common clock: prime/y/fifth and two coefficient lists:",p,iy,iz,f.all_coeffs(),g1.all_coeffs(),"resultant",res,flush=True)
