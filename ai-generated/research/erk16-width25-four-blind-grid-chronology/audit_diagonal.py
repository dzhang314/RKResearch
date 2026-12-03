"""Check the exceptional node polynomials by direct quotient-ring determinants (standard library)."""
from pathlib import Path
from importlib import util
here=Path(__file__).resolve().parent
old=here.parent/'erk16-width25-nine-h-pairs-cardinal-chronology'
spec=util.spec_from_file_location('previous_matrix_audit',old/'audit.py')
aux=util.module_from_spec(spec); spec.loader.exec_module(aux)
p=aux.p
ev,mat,det=aux.ev,aux.mat,aux.det
def deriv(c):return [i*x%p for i,x in enumerate(c) if i]
for mode in ('row','col'):
    # Independent of both the previous value-polynomial files and their elimination.
    S=[int(c)%p for c in (here/(mode+'-diagonal-node.txt')).read_text().splitlines()]
    previous=None; tested=0; dig=0
    for a in range(2,p):
        A=ev(aux.K7,a); B=ev(aux.K8,a)
        W=(A*ev(deriv(aux.K8),a)-B*ev(deriv(aux.K7),a))%p
        if not A or not W or not ev(S,a):continue
        F=[(A*x-B*y)%p for x,y in zip(aux.K8,aux.K7+[0])]
        Q=[F[-1]]
        for i in range(7,0,-1):Q.insert(0,(F[i]+a*Q[0])%p)
        assert (F[0]+a*Q[0])%p==0
        u=pow(Q[-1],-1,p);q=[v*u%p for v in Q]
        D=sum((aux.scale//(i+2))*c*pow(a,i+2,p) for i,c in enumerate(Q))%p
        if mode=='row':
            denom=pow(a,3,p); Z=[0]+F; L=[0]*9
            for k,c in enumerate(Z):
                for j in range(k):
                    L[j]=(L[j]+c*(aux.scale//(k-j))*pow(a,k-j,p))%p
            L=[c*pow(denom,-1,p)%p for c in L]
            J=[1]; leader=1; obvious=pow(a,14,p)*W%p
        else:
            denom=a*A%p
            L=[0]+[(c*(aux.scale//(i+2)))%p for i,c in enumerate(Q)]
            J=aux.K7; leader=pow(A,6,p)
            obvious=pow(a*(a-1),7,p)*pow(A,6,p)*W%p
        value=D*pow(denom,-1,p)%p
        M,N=mat(J,q),mat(L,q)
        raw=det([[(value*x-y)%p for x,y in zip(m,n)] for m,n in zip(M,N)])
        # Norm normalized to monic; resultant's leading coefficient is supplied separately.
        raw=raw*pow(det(M),-1,p)*leader*pow(denom,7,p)%p
        factor=raw*pow(obvious*ev(S,a)%p,-1,p)%p
        if previous is None:previous=factor
        assert previous==factor!=0
        dig=(dig*79+raw)%p
        tested+=1
        if tested==165:break
    assert tested==165
    print(mode,'direct seven-dimensional determinant equality at',tested,'nonpole arguments modulo',p,'constant',previous,'digest',dig)
