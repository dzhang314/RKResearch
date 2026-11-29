import flint,sys
import replay as sc
u=sc.u;F=flint.fmpq
I,G,Pi,q,op,gs=sc.I,sc.G,sc.Pi,sc.q,sc.op,sc.gs
def rankmark(p,a0,b0,log=True):
 K,a,b,red,ev,sp=u.residue(p,a0,b0);X=K.gen();Y=1-X;d=1-b
 Q=K([ev(t) for t in q]);z0=K([0])[0];one=K([1])[0]
 assert ev(Pi)==0
 _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=u.model(K,a,b)
 def K5(x,y):
    A=(x+x-1);B=(y+y-1)
    L,R=[one,A],[one,B]
    for i in range(1,5):
        L.append(((2*i+1)*A*L[-1]-i*L[-2])/(i+1))
        R.append(((2*i+1)*B*R[-1]-i*R[-2])/(i+1))
    return sum(((2*i+1)*L[i]*R[i] for i in range(6)),z0)
 def it(U):return sum((U[j]/(j+1) for j in range(U.degree()+1)),z0)
 O=X*(X-1)*(X-a)*(X-d)
 def mass(x):
    m,r=divmod(O,X-x);assert r.is_zero()
    return (it(m*Q)-rho*Q(s)/(x-s))/(O.derivative()(x)*Q(x))
 B0,BA,BD,B1=map(mass,[z0,a,d,one]);B8=one/D8
 D=one/B0-36
 J=lambda x:x**5/5-a*x**4/2+a*a*x**3/3
 j_a,j_s=J(a),J(s)
 ℓ=-j_s*K5(z0,a)+j_a*K5(z0,s)
 n=j_s**2*(1/BA-K5(a,a))+2*j_s*j_a*K5(a,s)+j_a**2*(1/B8-K5(s,s))
 res=D*n-ℓ**2
 if log: print((p,a0,b0),'masses',list(map(int,[B0,BA,B8,BD,B1])),'P(a),P(s)',list(map(int,[j_a,j_s])),
       'D,n,scalar,residual',list(map(int,[D,n,ℓ,res])),flush=True)
 return tuple(map(int,[D,n,ℓ,res]))
if __name__=='__main__':
    assert rankmark(37,30,10)==(11,27,14,27)
    assert rankmark(29,10,14)==(11,12,14,23)
