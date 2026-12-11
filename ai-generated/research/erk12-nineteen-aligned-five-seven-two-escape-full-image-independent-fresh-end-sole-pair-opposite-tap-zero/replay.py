import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math
from gates import Df,prim_uni,aslist,m2u,fm,verify_patterns
C=flint.fmpz_mpoly_ctx.get(['t','u','w']);t,u,w=C.gens();I=C.constant
def prim(P):
    if not P:return P
    return P//math.gcd(*map(int,P.to_dict().values()))
Q=flint.fmpq_mpoly_ctx.get(['t','u','w','X']);T,U,W,X=Q.gens()
f=X**2*(X-2*T)**2;g=(1-X)*(1-X-U)*(1-X-2*U)*(1-X-U*W)
J3=Q.from_dict({k[:-1]+(k[-1]+3,):v/math.prod(range(k[-1]+1,k[-1]+4))for k,v in f.to_dict().items()})
QH={}
for(*a,j),v in (g*J3).to_dict().items():QH[tuple(a)]=QH.get(tuple(a),0)+v/(j+1)
den=math.lcm(*(int(k.q)for k in QH.values()))
H=prim(C.from_dict({a:int(v.p)*(den//int(v.q))for a,v in QH.items()}))
R,r=divmod(16*Df(u*w)-w**3*(3*w*w-15*w+20)*Df(2*u),w-2);assert not r
BJ=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)]).inv()
ell_f=[j*(2*t)**(j-1)for j in range(1,6)]
ell_r=[]
for j in range(1,6):
    q,r=divmod(u**(j-1)*(16*w**j-2**j*w**3*(3*w*w-15*w+20)),w*(w-2));assert not r;ell_r.append(q)
r_r=[u**(j-1)*(16+(7-15*w)*2**j)for j in range(1,6)]
def bj(vec):return [sum(int(BJ[i,j])*vec[j]for j in range(5))for i in range(5)]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),I(0))
M,N=bj(ell_r),bj(r_r)
L0,L1=dot(M,ell_f),M[0]
E0,E1=dot(N,ell_f),N[0]
E=prim(L0*E1-L1*E0)

E,r=divmod(E,t*u*(w-1));assert not r
E=prim(E)
assert H.degrees()==(2,3,1) and E.degrees()==(3,6,3) and R.degrees()==(0,5,4)
P=prim(R.resultant(H,'w'));F=prim(E.resultant(H,'w'))
assert P.degrees()==(8,14,0) and F.degrees()==(9,13,0)
T=prim(P.resultant(F,'u'))
assert T.degrees()==(230,0,0)
S=prim_uni(flint.fmpz_poly([int(T.to_dict().get((j,0,0),0))for j in range(231)]))
unit,fac=S.factor()
D={p.degree():prim_uni(p)for p,e in fac if p.degree()in (8,102)}
assert set(D)=={8,102}
x=flint.fmpz_poly([0,1])
P24=24*x*x-9*x+1;P30=30*x*x-10*x+1;P44=44*x*x-12*x+1
P8=flint.fmpz_poly([16,-672,12638,-138160,956725,-4286590,12126400,-19819800,14374800])
assert D[8]==P8 and S==prim_uni(P24*P30**3*P44**12*P8**12*D[102])
assert all(p[1]**2-4*p[2]*p[0]<0 for p in (P24,P30,P44))
print('nonzero opposite final tap: exact degree230 projection leaves P8 and P102 after three negative-discriminant factors')
verify_patterns(D[8],[(13,[4,4]),(29,[2,6])])
verify_patterns(D[102],[(13,[1,5,5,36,55]),(17,[2,7,7,12,13,18,43]),(19,[1,6,24,30,41]),(29,[2,13,14,17,56])])

for d,p,t0,u0 in [(8,19,17,14),(102,13,5,3)]:
    T=fm(D[d],p);assert T.degree()==d and T(t0)==0 and T.derivative()(t0)!=0
    pp,fp=[m2u(A,p,1,{0:t0})for A in (P,F)]
    x0=flint.nmod_poly([0,1],p)
    assert pp.degree()==14 and fp.degree()==13
    assert pp.gcd(fp)==(x0-u0)**(3 if d==8 else 1)
    rr,hh,ee=[m2u(A,p,2,{0:t0,1:u0})for A in (R,H,E)]
    assert rr.degree()==4 and ee.degree()==3
    if d==8:
        assert not hh and rr.gcd(ee).degree()==0
        print('P8 at 19: t17 forces u14; H identically zero, full-degree original Rr and E coprime')
        continue
    assert hh.degree()==1
    w0=6
    assert rr.gcd(hh).gcd(ee)==x0-w0
    def ev(A):return sum(int(v)*pow(t0,i,p)*pow(u0,j,p)*pow(w0,k,p)for(i,j,k),v in A.to_dict().items())%p
    pi=[ev(A)for A in M]
    Pp=2*t0%p
    pi0=pi[0];pip=sum(v*pow(Pp,j+1,p)for j,v in enumerate(pi))%p
    piD=sum((j+1)*v*pow(Pp,j,p)for j,v in enumerate(pi))%p
    dd=Df(Pp)%p;dD=(660*Pp**4-1320*Pp**3+900*Pp**2-240*Pp+20)%p
    assert dd and piD
    Pλ=sum(v*x0**(j+1)for j,v in enumerate(pi))
    C1,r=divmod(dd*Pλ-pip*Df(x0),x0-Pp)
    C2=((x0-Pp)*pip-x0*Pp*dd*pi0)*piD+x0*Pp*pip*dD*pi0
    assert not r and C1.degree()==4 and aslist(C1)==[3,2,2,9,5]
    assert aslist(C2)==[2]
    print('P102 at 13: t5,u3,w6; original tail degree-four C1 integralizes lambda, C2 is nonzero constant 2')
print('fresh-end sole pair in mixed L11: opposite final tap is zero')
