import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math
C=flint.fmpz_mpoly_ctx.get(['t','u','a','b']);t,u,a,b=C.gens()
def P(s,h):
    return [6*(h-1)*(h*h-2*h-2),4*h*(3*h*h-10*h+2)*s,12*h*h*(2*h-7)*s*s,48*h*h*(h-4)*s**3,80*h*h*(h-5)*s**4]
x=P(t,a);y=P(u,b)
Bi=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)]).inv()
def prim(q):return q//math.gcd(*map(int,q.to_dict().values()))if q else q
L=prim(sum(x[i]*int(Bi[i,j])*y[j]for i in range(5)for j in range(5)))
F=L.derivative('t');G=L.derivative('u')

def getcurve():
    import flint,math,itertools
    from gates import Df
    Q=flint.fmpq_mpoly_ctx.get(['t','a','X']);t,a,X=Q.gens()
    C=flint.fmpz_mpoly_ctx.get(['t','a']);T,A=C.gens()
    def co(P,j):return Q.from_dict({(i,k,0):b for(i,k,n),b in P.to_dict().items()if n==j})
    def cv(P):
        d=P.to_dict();den=math.lcm(*(int(v.q)for v in d.values()));assert all(k[2]==0 for k in d)
        c={k[:2]:int(v.p)*(den//int(v.q))for k,v in d.items()};g=math.gcd(*c.values())
        return C.from_dict({k:v//g for k,v in c.items()})
    f=X**2*(X-2)**2;h=(X-a)*f
    xs=[2*a**(j-1)/(j+1)for j in range(1,6)]
    ys=[sum((a**(j-k)*k*2**(k-1)for k in range(2,j+1)),Q.constant(0))/(j+1)for j in range(1,6)]
    x=-sum(v*co(h,j)for j,v in enumerate(ys,1));g=sum(v*co(h,j)for j,v in enumerate(xs,1))
    eta=[t**j*(x*v+g*w)for j,(v,w) in enumerate(zip(xs,ys))]
    l=t*a
    qv=[2-40*l,360*l,-1200*l,1650*l,-792*l]
    R=g-sum(v*w for v,w in zip(eta,qv))
    hR=R*(20*t-2)-g*t*(660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20)
    kR=(R*(R-g)+2*hR*g)/4
    H=(X-t)*(X-2*t)*(kR*X*X-t*hR*g*X+R*g*t*t)
    F=H+co(H,0)*Df(X)
    FC=X*H
    B=cv(sum(v*co(FC-l*F,j)for j,v in enumerate(eta,1)))
    
    wanted=[6*(a-1)*(a*a-2*a-2),4*a*(3*a*a-10*a+2)*t,12*a*a*(2*a-7)*t*t,48*a*a*(a-4)*t**3,80*a*a*(a-5)*t**4]
    assert [45*q for q in eta]==wanted
    C0,r=divmod(B,T**4*A**2);assert not r and C0.degrees()==(10,10)
    return C0

A0=getcurve()
A=C.from_dict({(i,0,j,0):int(v)for(i,j),v in A0.to_dict().items()})
B=C.from_dict({(0,i,0,j):int(v)for(i,j),v in A0.to_dict().items()})

CZ=flint.fmpz_mpoly_ctx.get(['t','s','p']);T,S,Px=CZ.gens()
def sym(Q,prefer=1):
    D0={}
    for(i,j,k,l),v in Q.to_dict().items():
        z=(int(i+j),int(k),int(l));D0[z]=D0.get(z,0)+int(v)
    d={k:v for k,v in D0.items()if v}
    assert all(d.get((i,l,k),0)==v for(i,k,l),v in d.items())
    Z=[CZ.constant(2),S]
    for i in range(2,10):Z.append(S*Z[-1]-Px*Z[-2])
    return prim(sum(v*T**i*Px**l*(Z[k-l]if k>l else 1)for(i,k,l),v in d.items()if k>=l))
def diagnorm(Q):
    D0={}
    for(i,j,k,l),v in Q.to_dict().items():
        z=(int(i+j),0,int(k),int(l));D0[z]=D0.get(z,0)+int(v)
    return C.from_dict(D0)
K=diagnorm(F-G);K,r=divmod(K,a-b);assert not r
W=sym(L);X=W.derivative('t');Y=sym(K)
assert (W.degrees(),X.degrees(),Y.degrees())==((8,3,3),(7,3,3),(6,2,2))
X0=CZ.constant(1);X1=CZ.constant(0);Z0=CZ.constant(0);Z1=CZ.constant(1)
R0=[X0,Z0];R1=[X1,Z1]
for k in range(2,11):
    R0.append(S*R0[-1]-Px*R0[-2]);R1.append(S*R1[-1]-Px*R1[-2])
A1=prim(sum(int(v)*T**i*R0[j]for(i,j),v in A0.to_dict().items()))
A2=prim(sum(int(v)*T**i*R1[j]for(i,j),v in A0.to_dict().items()))
assert A1.degrees()==(10,8,5) and A2.degrees()==(10,9,4)

from gates import prim_uni,m2u,fm,verify_patterns,aslist,linr
R=[prim(P.resultant(Q,'p'))for P,Q in [(W,X),(W,Y),(X,Y),(W,A1)]]

def uni(P,j):
    return prim_uni(flint.fmpz_poly([int(P.to_dict().get((k,)+(0,)*(j-1),0))for k in range(P.degrees()[0]+1)]))

# On t=u,a=b the cross half-scale derivative is half the diagonal derivative.
def full_diagonal(P):
    d={}
    for(i,j,k,l),v in P.to_dict().items():
        d[(i+j,k+l)]=d.get((i+j,k+l),0)+int(v)
    return prim(flint.fmpz_mpoly_ctx.get(['t','a']).from_dict(d))
D0,D1=map(full_diagonal,(L,F))
rr=[uni(P.resultant(Q,'a'),2)for P,Q in [(D0,D1),(D0,A0),(D1,A0)]]
assert [p.degree()for p in rr]==[54,96,86] and rr[0].gcd(rr[1]).gcd(rr[2]).degree()==0
print('equal half scales, equal normalized pair clocks: exact t projections 54,96,86 have gcd one')

# Off the a=b diagonal use S=a+b,P=ab. First three gates are cross only.
T0=[uni(R[i].resultant(R[j],'s'),3)for i,j in [(0,1),(0,2),(1,2)]]
assert [p.degree()for p in T0]==[436,418,296]
K=T0[0].gcd(T0[1]).gcd(T0[2])
x=flint.fmpz_poly([0,1])
D={h.degree():prim_uni(h)for h,e in K.factor()[1]if h.degree()in (12,60)}
assert set(D)=={12,60} and K==prim_uni(x**6*D[12]**2*D[60])
print('equal half scales, unequal normalized pair clocks: exact t projections 436,418,296; gcd t^6 P12^2 P60')
verify_patterns(D[60],[(13,[1,4,17,38]),(17,[2,8,15,35]),(19,[3,3,25,29])])
verify_patterns(D[12],[(13,[1,4,7]),(17,[1,1,2,8]),(19,[2,3,3,4]),(29,[2,10])])
p,t0=13,7
for q in D.values():
    rr=fm(q,p);assert rr.degree()==q.degree() and rr(t0)==0 and rr.derivative()(t0)!=0
F0,F1,F2,Fc=[m2u(q,p,1,{0:t0,2:0})for q in R]
assert (F0.degree(),F1.degree(),F2.degree(),Fc.degree())==(9,6,-1,27)
assert F0.gcd(F1)==flint.nmod_poly([8,1],p) and F0.gcd(F1).gcd(Fc).degree()==0
print('both exact fields at p13,t7: cross gates force S5, genuine hull remainder projection excludes it')
print('bothfresh both-extremal with equal half scales is impossible')
