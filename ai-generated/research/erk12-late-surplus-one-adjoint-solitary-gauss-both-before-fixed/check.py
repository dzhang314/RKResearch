"""Two chronological rows recover the free clocks and a true Gaussian transfer, over the entire pole algebra."""
import runpy,itertools
from math import prod
from pathlib import Path
from collections import Counter
v0=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-first-inactive/check.py'))
s=v0['s'];p=s['p'];T=v0['T'];Q=v0['Q'];B=v0['B'];I=lambda f,z:int(f.integral()(int(z)))
def elem(poly):
    class E:
        def __init__(self,a):self.a=(a.a if isinstance(a,E) else a if type(a)==type(T) else T*0+int(a))%poly
        def __add__(self,b):return E(self.a+E(b).a)
        __radd__=__add__
        def __mul__(self,b):return E(self.a*E(b).a)
        __rmul__=__mul__
        def __neg__(self):return E(-self.a)
        def __sub__(self,b):return self+(-E(b))
        def __rsub__(self,b):return E(b)+(-self)
        def __pow__(self,n):return E(pow(self.a,int(n),poly))
        def __truediv__(self,b):
            a=E(b).a
            if not a:raise ZeroDivisionError
            g,u,_=a.xgcd(poly);assert g.degree()==0
            return self*E(u*pow(int(g[0]),-1,p))
        def __rtruediv__(self,b):return E(b)/self
        def __bool__(self):return bool(self.a)
        def __eq__(self,b):return self.a==E(b).a
        def __repr__(self):return str(self.a)
    return E
def solve(A,b):
    n=len(b);C=[[ *r,v] for r,v in zip(A,b)]
    for i in range(n):
        k=next(j for j in range(i,n) if C[j][i]);C[i],C[k]=C[k],C[i]
        C[i]=[q/C[i][i] for q in C[i]]
        for j in range(n):
            if i!=j:C[j]=[a-C[j][i]*q for a,q in zip(C[j],C[i])]
    return [r[-1] for r in C]
def fifth(z,v,l,vs):
    m=[z*z/2+2*v,z**3/3+4*v/3,z**4/4+(2-z)*v]
    u=solve([[q**j for q in l] for j in range(1,len(l)+1)],m[:len(l)])
    return 2*(1-z)*v+sum(t*(q-2)*w for t,q,w in zip(u,l,vs))
def main():
    ct=Counter()
    F=lambda y:y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)%p
    for ti,t in enumerate(s['roots'][:4]):
        G=[int(s['red'](q)[0]) for q in s['gauss'](t)]
        pole=sum(a*F(j)*prod(T-g for g in G if j!=g) for a,j in zip((5,8,5),G))
        assert pole.degree()==2
        for pp,k0 in pole.factor()[1]:
            assert k0==1
            K=elem(pp);r=K(T);O=K(1);Z=K(0)
            for ei,bi in itertools.permutations(range(3),2):
                e,g=G[ei],G[bi];bm=2*g*pow(e,-1,p)%p;b=K(bm);H=F(g)*(e-r)/(3*F(e)*(g-r))
                A=[K(I(T**j*Q,bm)) for j in range(2)];bb=K(I(B,bm))
                for vi,v in enumerate(s['fixed'][1:]):
                    zm=2*int(s['red'](v)[0])*pow(e,-1,p)%p
                    def run():
                        z=K(zm);D=[K(I(T**j*Q,zm)) for j in range(3)];J=[K(I(T**j*B,zm)) for j in range(2)]
                        k,l=solve([[A[1]+4*H/5,-A[0]],[D[2]-b*D[1],b*D[0]-D[1]]],[4*H/5-bb,b*J[0]-J[1]])
                        x=l/k;Rb=K(int(B(bm)))+(k*b-l)*K(int(Q(bm)))
                        q=(J[0]+k*D[1]-l*D[0])/Rb
                        cc=q*K(int(Q(bm)))*(b-x)
                        y=(D[2]-x*D[1]-b*cc)/(D[1]-x*D[0]-cc)
                        nodes=[Z,O,2*O,x,y,b];assert all(j!=i for i,j in itertools.combinations(nodes,2))
                        vx=x*x*(x-2)/4;vy=(y*y*(y-2)**2/4+k*(y-x)*y*(y-1)*(y-2))/(y-2)
                        h1=-O/4;hx=fifth(x,vx,[O,2*O],[h1,O]);hy=fifth(y,vy,[O,2*O,x],[h1,O,vx])
                        vals=[Z,-O/3,O/3,hx+4*vx/3,hy+4*vy/3,H]
                        weights=solve([[a**j for a in nodes] for j in range(6)],[z**(j+1)/(j+1) for j in range(6)])
                        assert weights[-1]==q
                        assert sum(a*w for a,w in zip(weights,vals))
                    run();ct['excluded_degree']+=pp.degree()
    assert ct=={'excluded_degree':288}
    print('All 144 assignments checked at every irreducible factor of the genuine pole quadratic (288 roots with degree counted).')
    print('Every two-row, transfer, clock, and interpolation denominator is a unit in every retained residue field; every original fifth-defect moment is nonzero.')
if __name__=='__main__':main()
