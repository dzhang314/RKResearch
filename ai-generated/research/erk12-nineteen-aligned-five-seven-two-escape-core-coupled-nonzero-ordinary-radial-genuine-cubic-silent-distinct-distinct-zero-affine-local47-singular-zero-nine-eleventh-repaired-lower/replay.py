from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations,permutations
from sympy.polys.rings import ring
from sympy.polys.domains import GF

base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-eleventh-scaled-donor-source","5bbf776de72cadfce6bfc28b132bf14014cbe6df07a6df644f2dbc64f3ef2215"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-second-square","f05d79f64a7307c5f3d7a8da8954825c11674e3ef152a4b4e4f98f042369bdcd"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-ingress","d19b852ade9fdef556f913bd4c872d69e4618efc743aeb6b2210b94f963eaff0"]]
for name,d in pins:
    assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='ddeaf3bd7d8bf39b7c2f20cc051c3099cab2cd2e1942847820f9498d016860e9'
N={'__file__':str(f)}
buf=StringIO()
with redirect_stdout(buf):
    exec(compile(f.read_text(),str(f),'exec'),N)
assert buf.getvalue()==(f.parent/'replay.expected.txt').read_text()
K=GF(47)
R,x=ring('x',K)
def quo(p,q):
    a,b=divmod(R(p),q)
    assert b==R.zero
    return a
def det(a,one):
    def term(q):
        u=one
        for i,j in enumerate(q):
            u=u*a[i][j]
        return (-1)**sum(u>v for i,u in enumerate(q)for v in q[i+1:])*u
    return sum((term(j)for j in permutations(range(len(a)))),one-one)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
z,Vz,Wz=(K(N[j][0])for j in ('z','Vz','Wz'))
y1=K(N['y'][1]);Vy=K(N['Vy'][0]);VY=K(N['V'][0]);q2=K(N['q2t'][0])
assert (z,Vy,VY,q2,y1)==tuple(map(K,(29,44,43,36,35)))
d=x-2
P=-K(4)/3
m=K.one/3+5*d/3-5*(x-1)*d/12
d0=-8*d
f0=lambda u:-u*u*(u-2)
wh=lambda u:u*u*(u-1)*(3*u-7)/3
w0=lambda u,v:(-u**3*(3*u*u-15*u+20)+(14-3*u*u-3*u)*v)/12
bb=lambda u,v:[u,u*u,u**3,v,u**4+(u-1)*v/5]
gg=lambda u,v:[(u*u-v)/2,(u**3-v)/3,(u**4+(u-2)*v)/4,(1-u)*v,(u**5+v*(u*u+u-3))/5]
phi=lambda u,v:P-m(u)*v
assert Vz==-z*(z-2)*(3*z-2) and Wz==phi(z,Vz)==w0(z,Vz)
y=K(2)
N0=quo(12*P+x**3*(3*x*x-15*x+20),d)
assert N0(z)==d0(z)*Vz

def center_fit(data,f):
    p2,eta,g1,g2,t1=map(K,data)
    a=K(5)*((7*p2)/8-(3*g1)/4+g2/2-t1)/4
    p1=g1+4*eta
    p22=g2+4*eta+4*a/5
    p3=(p2-2*p1+4*p22+16*a)/8
    p=p2+p1*d+p22*d*d+p3*d**3+a*d**4
    assert p(K.zero)==K.zero
    c=[p.get((j,),K.zero)for j in (1,2,3)]+[eta-a/5,a]
    h=f(x,f0(x),wh(x))-dot(c,bb(x,f0(x)))
    assert quo(h,d).rem(d*d)==R.zero if hasattr(quo(h,d),'rem') else quo(h,d)%(d*d)==R.zero
    assert all(dot(c,bb(u,v))==f(u,v,w)for u,v,w in
               ((K.one,K.one,K.zero),(y,K(-4),K.zero),(y,K.zero,-K(4)/3)))
    return c

drv=lambda u,v,w:(u-1)*v
dr= center_fit((0,1,-4,-8,0),drv)
df=lambda u,v:(u-1)*v-dot(dr,bb(u,v))
As=[];Bs=[];Cs=[]
tt=lambda u,v,w:u**5
xv=lambda u,v,w:u*u*v
ww=lambda u,v,w:w
for i,(data,F) in enumerate(zip(((32,0,80,80,1),(0,4,-16,-32,1),(-K(4)/3,-K.one/3,K(4)/3,K(19)/3,0)),
                                 (tt,xv,ww))):
    ft=center_fit(data,F)
    l0=(-1,3,0)[i]
    s0=lambda u,k=i:u**6/6 if k==0 else u*0
    vw=lambda u,v,w:dot(ft,gg(u,v))-s0(u)-l0*w
    A0,A1=vw(K.one,K.one,K.zero),vw(y,K(-4),K.zero)/(-4)
    Fh=quo(vw(x,f0(x),wh(x)),d)
    assert Fh(y)/(-4)==A1+(Fh(y)/(-4)-A1)
    ell=3*(Fh(y)/(-4)-A1)
    der=(-Fh.diff(0)(y)+Fh(y))/4+2*ell/3
    far=(vw(z,Vz,Wz)-ell*(z-2)*Wz)/Vz
    dZ=z-2
    c= A0-A1+der
    h=(far-A1-der*dZ)/(dZ*dZ)
    c3=(h-c)/(dZ+1)
    pl=A1+der*d+(c+c3)*d*d+c3*d**3
    assert pl(K.one)==A0 and pl(y)==A1 and pl(z)==far
    an=vw(x,K.zero,w0(x,K.zero))-ell*d*P
    bn=vw(x,K.one,w0(x,K.one))-vw(x,K.zero,w0(x,K.zero))-pl+ell*d*m
    Ahat=quo(an,d); Bhat=quo(bn,d)
    assert (Ahat+Bhat*f0(x))%(d*d)==R.zero and Ahat(z)+Bhat(z)*Vz==K.zero
    As.append(quo(Ahat,d*d));Bs.append(quo(Bhat,d))
    Cs.append(F(z,Vz,Wz)-dot(ft,bb(z,Vz))-l0*df(z,Vz))
As.append(quo(-N0,d*d));Bs.append(quo(d0,d))
Cs.append(15*(z-2)*(Vz-f0(z)))
b0=[-K.one/2,3*K.one/2,-3*K.one/2,K(15)]
rp = [2*q2,-2*q2,-q2,K.zero];pd=list(map(K,(-2,6,-6,60)));qd=[K.zero,K.one,K(5)/12,K.zero]
bc=[a*(K.one/VY-K.one/Vy)-y1*(b/Vy+c)for a,b,c in zip(rp,pd,qd)]
assert bc==list(map(K,(14,29,26,42)))
cols=[list(c)for c in zip(b0,Cs,bc)]
dm=[det([cols[j]for j in ii],K.one)for ii in combinations(range(4),3)]
print('exact first repaired donor column and four true donor minors',bc,dm,flush=True)
if all(a==K.zero for a in dm):
    print('repaired donor rank unpaid; no I/H or clock assertion',flush=True)
    raise SystemExit(0)
I1=det([[b,*c]for b,c in zip(Bs,cols)],R.one)
H3=det([[-a,*c]for a,c in zip(As,cols)],R.one)
Ib=d*I1;Hb=d*d*H3
assert I1.degree()<=1 and H3.degree()<=3
qbar=d*d;tbar=d*(x-z)
K0,U0=K(46),K(24)
assert U0==-(K(69)/44)*K0
tR1=(x-1)*d*(-1+d/22)/q2
tR2=(x-1)*d*d/(3*q2)
sq=-(K0*tR1+U0*tR2)*Ib*Hb
Uq=quo(sq,(x-1)*qbar*tbar*d)
assert Uq==21*K0*I1*H3/(44*q2)
print('original I1,H3 and full true deflated square residue',I1,H3,Uq,flush=True)
print('degrees, gcd of I1/H3, and true deflated values at 0,1,2,far',I1.degree(),H3.degree(),Uq.degree(),I1.gcd(H3),[Uq(K(a))for a in (0,1,2,z)],flush=True)
