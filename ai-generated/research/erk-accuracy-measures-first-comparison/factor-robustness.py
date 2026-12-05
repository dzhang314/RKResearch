"""Weighting sensitivity and rotation of the empirical subspace."""
from factors import *
from collections import Counter
taxonomy={
'quadratic decay':'scalar decay','cubic decay':'scalar decay','reciprocal growth':'scalar growth','exponential decay rate':'scalar growth','tanh relaxation':'scalar decay','logistic':'scalar decay','rational nonlinear decay':'scalar decay',
'linear decay':'linear','linear growth':'linear','damped rotation':'linear','harmonic oscillator':'mechanics','nonnormal transient':'linear','stiff separated modes':'linear',
'pendulum':'mechanics','Duffing':'mechanics','van der Pol':'nonlinear oscillations','state-frequency rotation':'nonlinear oscillations','Kepler':'mechanics','forced oscillator':'mechanics',
'Lotka–Volterra':'population','Brusselator':'kinetics','Robertson-type kinetics':'kinetics','Lorenz':'chaos',
'triangular exponential':'coupled nonlinear','coupled scale':'linear','polynomial clock':'nonautonomous'}
assert set(n for _,n,_ in F)==set(taxonomy)
def family_matrix(weighting):
    by=Counter(b for b,n,w in F);bc=Counter((b,taxonomy[n]) for b,n,w in F)
    c=Counter(b for b,_ in bc)
    V=[]
    for b,n,w in F:
        if weighting=='equal systems':weight=1
        elif weighting=='equal blocks':weight=1/by[b]
        elif weighting=='equal classes within blocks':weight=1/(c[b]*bc[b,taxonomy[n]])
        elif weighting=='equal error mechanisms':weight=(.5 if b in ('local truncation','global truncation') else 1)/by[b]
        V.append(w*np.sqrt(weight))
    return np.column_stack(V)
print('\nSensitivity to feature weighting')
for kind in ('equal systems','equal blocks','equal classes within blocks','equal error mechanisms'):
    X=family_matrix(kind)
    uu,ss,vv=np.linalg.svd(X,full_matrices=False);ee=ss**2/sum(ss**2)
    print(kind,'variance',np.round(ee[:4],3),'top3 total',round(sum(ee[:3]),3),'subspace cosines',np.round(np.linalg.svd(u[:,:3].T@uu[:,:3],compute_uv=False),3))
# Orthogonal varimax on scaled loading rows, using balanced block-mean errors as anchors
# This only rotates pre-existing components and does not establish statistical independence.
def varimax(Phi,iters=100,tol=1e-7):
    p,k=Phi.shape;R=np.eye(k);d=0
    for _ in range(iters):
        lam=Phi@R
        U,s,V=np.linalg.svd(Phi.T@(lam**3-lam@np.diag(np.sum(lam**2,axis=0))/p))
        R=U@V;last=d;d=sum(s)
        if d<=last*(1+tol):break
    return R
blockload=np.array([[cor(np.mean([w for a,n,w in F if a==b],axis=0),u[:,i]) for i in range(3)] for b in blocks])
rot=varimax(blockload);axes=u[:,:3]@rot
print('Varimax rotation of block means')
for b,row in zip(blocks,blockload@rot):print(b,np.round(row,3))
print('candidate correlations with rotated directions')
for k,x in zip(keys,R):print(k,np.round([cor(x,axes[:,j]) for j in range(3)],3))
