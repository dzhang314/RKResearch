"""Convex-hull novelty and duplicate-invariant effective coverages.
Input matrices are trace-normalized, PSD principal squared-error forms.
All numerical optimizations report a primal/dual gap. No clustering or fitted
regime weights. Numerical tolerance is for solver convergence, not selection."""
import math
import numpy as np
from scipy.optimize import minimize
def projection(points,target=None):
    # Hilbert rows X_i, project target onto convex hull. Center for stability.
    X=np.asarray(points,dtype=float)
    if len(X)==0:raise ValueError("empty reference hull")
    T=np.zeros(X.shape[1]) if target is None else np.asarray(target,dtype=float)
    Y=X-T
    K=Y@Y.T;N=len(X)
    if N==1:
        d2=float(K[0,0]);return d2,0,np.ones(1)
    # Scale the objective purely to facilitate numerical convergence.
    sc=max(float(np.max(np.abs(K))),1e-100);A=K/sc
    obj=lambda w:float(w@A@w)
    jac=lambda w:2*A@w
    w0=np.full(N,1/N)
    sol=minimize(obj,w0,jac=jac,method='SLSQP',bounds=[(0,1)]*N,
                 constraints=[dict(type='eq',fun=lambda w:w.sum()-1,jac=lambda w:np.ones(N))],
                 options=dict(ftol=2e-14,maxiter=1500))
    w=np.maximum(sol.x,0);w/=sum(w)
    # Refine using an active-set least-squares KKT solve on the support. Only
    # use a refinement if feasible and better; solver tolerance not a coverage cutoff.
    for _ in range(min(N+2,40)):
        d=w@K;enter=int(np.argmin(d));active=sorted(set(np.flatnonzero(w>1e-10))|{enter})
        B=A[np.ix_(active,active)];n=len(B)
        block=np.block([[B,np.ones((n,1))],[np.ones((1,n)),np.zeros((1,1))]])
        z=np.linalg.lstsq(block,np.r_[np.zeros(n),1],rcond=None)[0][:-1]
        if min(z)<-1e-9:break
        z=np.maximum(z,0);z/=sum(z);v=np.zeros(N);v[active]=z
        if obj(v)<obj(w)+1e-15:w=v
        else:break
        d=w@K;gap=float(w@d-min(d))
        if gap<1e-11:break
    # Distance upper from actual point. Lower from unit normal separating plane
    # (dual norm). This remains useful for near-zero distances.
    y=w@Y;upper=float(np.linalg.norm(y))
    dots=Y@y
    lower=max(0.,float(min(dots)/upper)) if upper>0 else 0.
    lower=min(lower,upper) # guard floating error only
    return upper*upper, upper-lower,w
def column_projection(points,target=None):
    # Column generation for a large path grid. Solve only a small active
    # simplex, but evaluate the dual normal against ALL points.
    X=np.asarray(points,float);T=np.zeros(X.shape[1]) if target is None else np.asarray(target,float)
    Y=X-T;active=[int(np.argmin(np.einsum('ij,ij->i',Y,Y)))]
    for step in range(1000):
        _,_,w=projection(Y[active]);v=w@Y[active];upper=float(np.linalg.norm(v))
        dots=Y@v;j=int(np.argmin(dots));lower=min(upper,max(0.,float(dots[j]/upper))) if upper else 0.
        gap=upper-lower
        if gap<2e-8 or j in active:return upper*upper,gap,len(active)
        active=[i for i,a in zip(active,w) if a>1e-12]+[j]
    return upper*upper,gap,len(active)
def capacity_large(Qs):
    X=flattened(Qs);D=np.linalg.norm(X,axis=1);assert min(D)>0
    a,ga,na=column_projection(X);b,gb,nb=column_projection(X/D[:,None]);assert a>0 and b>0
    return (1/a,1/b),(ga,gb),(na,nb)
def form_matrix(M):
    L=np.asarray(M,float);scale=float(np.linalg.norm(L))
    if not scale:return None
    L=L/scale;return L.T@L
def flattened(Qs):return np.array([np.asarray(a,float).ravel() for a in Qs])
def capacity(Qs):
    X=flattened(Qs);D=np.linalg.norm(X,axis=1)
    X=X[D>0];D=D[D>0]
    if not len(X):return (0.,0.), (0.,0.)
    a,ga,w=projection(X);b,gb,v=projection(X/D[:,None]);assert a>0 and b>0
    # Return effective count estimates and absolute norm dual gaps separately.
    return (1/a,1/b),(ga,gb)
def novelty(Q,base):
    a,gap,_=projection(flattened(base),np.asarray(Q).ravel())
    return math.sqrt(a),gap
def compare(Q,R):
    a=np.asarray(Q).ravel();b=np.asarray(R).ravel()
    return float(a@b/(np.linalg.norm(a)*np.linalg.norm(b)))
def report(cases):
    """cases=[{id, family, domain, Q}]. All heldout cases are tested, no random
    cluster weighting; family maximum for worst uncovered shape."""
    q=[x['Q'] for x in cases]
    result={}
    for key in ('family','domain'):
        labels=sorted(set(x[key] for x in cases));out={}
        for l in labels:
            mine=[x for x in cases if x[key]==l];base=[x['Q'] for x in cases if x[key]!=l]
            if not base:continue
            d=[novelty(x['Q'],base) for x in mine]
            (a,b),g=capacity(base)
            out[l]={'n':len(d),'maximum':max(x[0] for x in d),'median':float(np.median([x[0] for x in d])),
                    'gap':max(x[1] for x in d),'Cvis_without':a,'Cshape_without':b,'capacity_gaps':g}
        result[key]=out
    result['Cvis_Cshape'],result['capacity_gaps']=capacity(q)
    result['count']=len(q)
    return result
def sanity():
    a=np.diag([1.,0,0]);b=np.diag([0,1.,0]);c=.2*a+.8*b
    vals,gaps=capacity([a,b]);assert np.allclose(vals,[2,2],atol=2e-10)
    vals1,_=capacity([a,a,a,b,c]);assert np.allclose(vals,vals1,atol=2e-10)
    assert novelty(c,[a,b])[0]<1e-8
    v=np.eye(3)/3;x,_=capacity([v,v]);assert np.allclose(x,[3,1],atol=1e-10)
    d,_=novelty(np.diag([0,0,1.]),[a,b]);assert abs(d-math.sqrt(1.5))<1e-10
    # Nonorthogonal rank-one directions: exact formula 2/(1+Frob cosine).
    u=np.array([.8,.6,0]);B=np.outer(u,u);x,_=capacity([a,B]);assert np.allclose(x,[2/(1+.64)]*2,atol=1e-9)
    print("Projection, capacity, duplicate, convex-mixture, and cone-normalization controls passed.")
if __name__=='__main__':sanity()
