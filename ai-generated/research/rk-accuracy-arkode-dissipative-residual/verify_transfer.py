import numpy as np
from scipy.linalg import block_diag
rng=np.random.default_rng(20261222)
eye=np.eye
maxdiff=0.; maxratio=0.; phasegap=0.
for k in range(120):
    s=2+k%5
    n=2+k%6
    g=float(rng.uniform(.15,1.2))
    A=g*eye(s)+np.tril(rng.normal(size=(s,s))*.3,-1)
    b=rng.normal(size=s); b/=np.sum(b)
    mu=float(rng.uniform(0,.8))
    h=float(rng.uniform(.1,2))
    V=rng.normal(size=(n,n)); W=rng.normal(size=(n,n))
    J=W-W.T-V.T@V-mu*eye(n)
    R=np.linalg.inv(eye(n)-h*g*J); X=R-eye(n)
    N=A/g-eye(s)
    v=b.copy(); rows=[np.zeros((n,s*n)),np.zeros((n,s*n))]
    for j in range(s):
        rows[0]+=np.kron(v[None,:],np.linalg.matrix_power(X,j+1))/g
        rows[1]+=np.kron(v[None,:],R@np.linalg.matrix_power(X,j))/g
        v=v@N
    B=np.kron(b[None,:],eye(n))
    # Direct reevaluated residual system
    L=eye(s*n)-h*np.kron(A,J)
    E=np.linalg.solve(L,eye(s*n))
    direct0=h*J@B@E
    # Direct deduced predecessor residual system:
    # e = h A J e + (I+N) d, then h f_diff = h J e + d/g.
    direct1=h*J@B@E@np.kron(A/g,eye(n))+B/g
    for row,D in zip(rows,[direct0,direct1]):
        maxdiff=max(maxdiff,np.linalg.norm(row-D)/(1+np.linalg.norm(D)))
    # Upper envelope via sampled unit circle plus a generous derivative correction.
    th=np.linspace(0,2*np.pi,8193)
    v=b.copy(); r=(1+np.exp(1j*th))/(2*(1+h*g*mu)); x=r-1
    q0=np.zeros((len(th),s),complex);q1=q0.copy()
    for j in range(s):
        q0+=x[:,None]**(j+1)*v[None,:]/g
        q1+=r[:,None]*x[:,None]**j*v[None,:]/g
        v=v@N
    for row,q in zip(rows,[q0,q1]):
        maxratio=max(maxratio,np.linalg.norm(row,2)/np.max(np.linalg.norm(q,axis=1)))
    # Exact construction of complex phase (real normal 2D block).
    theta=float(rng.uniform(-3,3)); T=np.exp(1j*theta); H=(T-1)/(T+1)
    assert abs(H.real)<1e-10
    Jr=-(mu)*eye(2)+(1+h*g*mu)/(h*g)*np.array([[0,-H.imag],[H.imag,0]])
    Rr=np.linalg.inv(eye(2)-h*g*Jr); Xr=Rr-eye(2)
    r=(1+T)/(2*(1+h*g*mu)); x=r-1
    v=b.copy(); q=[np.zeros(s,complex),np.zeros(s,complex)]; out=[np.zeros((2,2*s)),np.zeros((2,2*s))]
    for j in range(s):
        q[0]+=v*x**(j+1)/g;q[1]+=v*r*x**j/g
        out[0]+=np.kron(v[None,:],np.linalg.matrix_power(Xr,j+1))/g
        out[1]+=np.kron(v[None,:],Rr@np.linalg.matrix_power(Xr,j))/g
        v=v@N
    for o,qq in zip(out,q):
        phasegap=max(phasegap,abs(np.linalg.norm(o,2)-np.linalg.norm(qq))/(1+np.linalg.norm(qq)))
print('120 synthetic positive SDIRK tableaux (not order constrained), both execution modes')
print('max relative transfer row difference',maxdiff,'largest actual / sampled gain',maxratio,'relative phase sharpness gap',phasegap)
assert maxdiff<1e-11 and maxratio<=1+1e-8 and phasegap<1e-11
