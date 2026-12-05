"""Finite characteristic-zero reconstruction with all divisions certified at a good place."""
from pathlib import Path
from collections import Counter
import runpy
from flint import nmod_poly
u=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))
s=u['s'];p=s['p']
def ratio(a,b=1):return a*pow(int(b)%p,-1,p)%p
Q=nmod_poly([0,2,-3,1],p);T=nmod_poly([0,1],p);B=T**2*(T-2)**2*ratio(1,4)
assert B.derivative()==Q
def solve(A,b):
    n=len(b);C=[[int(y)%p for y in [*r,v]] for r,v in zip(A,b)]
    for i in range(n):
        k=next(j for j in range(i,n) if C[j][i])
        C[i],C[k]=C[k],C[i];C[i]=[ratio(q,C[i][i]) for q in C[i]]
        for j in range(n):
            if i!=j:C[j]=[(a-C[j][i]*q)%p for a,q in zip(C[j],C[i])]
    return [r[-1] for r in C]
def fifth(z,v,sites,values):
    m=[ratio(z*z,2)+2*v,ratio(z**3,3)+ratio(4,3)*v,
       ratio(z**4,4)+(2-z)*v]
    b=solve([[a**j for a in sites] for j in range(1,len(sites)+1)],m[:len(sites)])
    return (2*(1-z)*v+sum(q*(a-2)*w for q,a,w in zip(b,sites,values)))%p
def main():
    ct=Counter()
    for t in s['roots'][:4]:
        gs=[int(s['red'](q)[0]) for q in s['gauss'](t)]
        for e in gs:
            for v in s['fixed'][1:]:
                z=ratio(2*int(s['red'](v)[0]),e)
                I=lambda P:int(P.integral()(z))
                A=[I(T**k*Q) for k in range(3)];E=[I(T**k*B) for k in range(2)]
                k,kx=solve([[A[i+1],-A[i]] for i in (0,1)],[-q for q in E])
                x=ratio(kx,k);y=ratio(A[2]-x*A[1],A[1]-x*A[0])
                assert len(set((0,1,2,x,y)))==5
                vx=ratio(x*x*(x-2),4);vy=ratio(int(B(y))+k*(y-x)*int(Q(y)),y-2)
                h1=ratio(-1,4);hx=fifth(x,vx,[1,2],[h1,1])
                hy=fifth(y,vy,[1,2,x],[h1,1,vx])
                sites=[0,1,2,x,y];P=[0,ratio(-1,3),ratio(1,3),hx+ratio(4,3)*vx,hy+ratio(4,3)*vy]
                b=solve([[q**j for q in sites] for j in range(5)],[ratio(z**(j+1),j+1) for j in range(5)])
                assert sum(a*q for a,q in zip(b,P))%p;ct['excluded']+=1
    assert ct=={'excluded':72}
    print('72 complete reconstructions on fixed donor/node/first-fixed-clock choices, all denominators nonzero.')
    print('In every case the original fixed-row moment on the fifth-grade defect is nonzero: first inactive must be one of the other Gauss sites.')
if __name__=='__main__':main()
