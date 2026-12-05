"""First-order independent-operation perturbation scores at the mathematical stages.

These are predictors of an RMS ensemble, not of deterministic RNE errors.
No actual rounded intermediate operations enter the predictor. The tape fixes
an implementation, including whether a multiply-add is fused and the RHS
expression evaluation. All magnitude calculations are in double precision
because these are diagnostic predictions, not interval certificates.
"""
import math
import numpy as np
from common import ispow2

def p2(a):
    return a!=0 and math.frexp(abs(a))[0]==.5

def errvar(z,mode):
    # Relative phase model u^2/6; fixed binade uniform absolute phase
    # model ulp(z)^2/12. Divide by u^2 here. Both use gradual normal arithmetic.
    if mode==0:return z*z/6
    if not z:return 0.
    return math.ldexp(1.,2*(math.frexp(abs(z))[1]-1))/3

def evec(z,mode):
    z=np.asarray(z,float)
    if mode==0:return z*z/6
    m,e=np.frexp(z)
    return np.where(m!=0,np.ldexp(np.ones(z.shape),2*(e-1))/3,0.)

def eadd(a,b,r,mode):
    # Use fixed structural zero-copy mask. An additional Sterbenz-aware model
    # masks narrowly interior 1/2..2 opposite signs (native operands nearby).
    a,b,r=np.asarray(a,float),np.asarray(b,float),np.asarray(r,float)
    ok=(a!=0)&(b!=0)
    if mode==2:
        x,y=abs(a),abs(b);ok&=~((np.signbit(a)!=np.signbit(b))&(x>.50001*y)&(x<1.99998*y))
    return np.where(ok,evec(r,min(mode,1)),0.)

def op_tape(P,t,y):
    # Evaluate the common expression DAG and compute all RHS sensitivities
    # to local additive primitive errors. Shared subexpressions use one node.
    out,v=P.calc(float(t),list(map(float,y)),all_values=True)
    d=P.d;M=len(v);g=np.zeros((M,d),float)
    for j,k in enumerate(P.outputs):g[k,j]+=1.
    V=np.zeros((M,3),float)
    for j in range(M-1,d,-1):
        op,*L=P.ops[j]
        if op=='const':continue
        a=L[0];x=v[a];G=g[j]
        if op=='neg':g[a]-=G;continue
        b=L[1];y=v[b]
        if op=='add':
            g[a]+=G;g[b]+=G
            u,w=x,y;rounding=(x!=0 and y!=0)
        elif op=='sub':
            g[a]+=G;g[b]-=G;u,w=x,-y;rounding=(x!=0 and y!=0)
        elif op=='mul':
            g[a]+=y*G;g[b]+=x*G
            rounding=not((a in P.const and p2(x))or (b in P.const and p2(y)))
            u=w=0.
        else:
            g[a]+=G/y;g[b]-=x*G/(y*y)
            assert b in P.const and p2(y);rounding=False;u=w=0.
        if not rounding:continue
        r=v[j]
        V[j,0]=errvar(r,0);V[j,1]=errvar(r,1);V[j,2]=V[j,1]
        if op in ('add','sub')and u*w<0 and .50001*abs(w)<abs(u)<1.99998*abs(w):V[j,2]=0.
    # columns y,t sensitivities, plus three covariance matrices of f errors.
    cov=np.einsum('mi,ma,mj->aij',g,V,g)
    return g[:d].T,g[d],cov

def var3(z):
    z=np.asarray(z,float);m,e=np.frexp(z)
    v=np.where(m!=0,np.ldexp(np.ones(z.shape),2*(e-1))/3,0.)
    return np.stack((z*z/6,v,v))

def add3(a,b,r):
    a,b,r=np.asarray(a,float),np.asarray(b,float),np.asarray(r,float)
    ok=(a!=0)&(b!=0)
    V=var3(r)*ok
    x,y=abs(a),abs(b)
    V[2]*=~((np.signbit(a)!=np.signbit(b))&(x>.50001*y)&(x<1.99998*y))
    return V

def row_both(R,K):
    # Both sum policies, all three phase models. Shared exact propagation tape.
    d=K.shape[1];s=np.zeros(d);V=np.zeros((2,3,d))
    for j,(i,a) in enumerate(R):
        z=K[i]*a;p=s+z;pow2=p2(a)
        if not pow2:
            q=var3(z);V[0]+=q
            if not j:V[1]+=q
        if j:
            w=add3(s,z,p);V[0]+=w
            V[1]+=w if pow2 else var3(p)
        s=p
    return s,V

def static_score(T,policy,h):
    A,b,c=T;bs=[float(a)for j,a in b];s=0.;pref=0.;prod=0.
    for i,a in enumerate(bs):
        if (not(policy&1)or i==0) and not p2(a):prod+=a*a
        s+=a
        if i:pref+=s*s
    Cstage=sum(float(a)**2 for j,a in b if A[j])
    Cstore=sum(a*a for a in bs)
    return math.sqrt((prod+pref+Cstage+Cstore+(0 if p2(h)else s*s))/6)

def predictions(T,P,t,x,h,reference):
    """Four policies × three phase models, increment/state energies.
    Retain the actual RHS derivative and nonlinear propagation; no fitted scale.
    """
    A0,b0,c0=T;A=[[(j,float(a))for j,a in r]for r in A0]
    b=[(j,float(a))for j,a in b0];c=list(map(float,c0));h=float(h);t=float(t);x=np.array(x,float)
    n=len(A);d=P.d;I=np.eye(d)
    bb=dict(b);k=np.array([[float(v)for v in r[2]]for r in reference[2]])
    Y=np.array([[float(v)for v in r[1]]for r in reference[2]])
    times=[float(r[0])for r in reference[2]]
    vals=[op_tape(P,t_i,y_i)for t_i,y_i in zip(times,Y)]
    G=[None]*n;H=[None]*n
    cols=[[]for i in range(n)]
    for j,R in enumerate(A):
        for i,a in R:cols[i].append((j,a))
    for i in range(n-1,-1,-1):
        g=h*bb.get(i,0.)*I
        for j,a in cols[i]:g=g+h*a*H[j]
        G[i]=g;H[i]=g@vals[i][0]
    # G_i and H_i are derivatives of the full output increment wrt slope
    # and stage value. Frobenius-norm summation includes cross-coordinate propagation.
    G2=[np.sum(g*g,axis=0)for g in G];H2=[np.sum(g*g,axis=0)for g in H]
    base=np.zeros(3)
    for i,(J,dt,C)in enumerate(vals):
        base+=np.einsum('ij,ajk,ik->a',G[i],C,G[i])
    dn=np.linalg.norm(np.array(reference[0],float));yn=np.linalg.norm(np.array(reference[1],float))
    assert dn>0 and yn>0
    # Reference stages coincide under all four mathematical operation graphs.
    # The variance terms differing by sum/update policy can be computed once.
    Erows=np.zeros((2,3));Eupdates=np.zeros((2,3))
    for i,R in enumerate(A):
        if R:
            r,v=row_both(R,k)
            Erows+=h*h*np.einsum('sam,m->sa',v,H2[i]);z=h*r
            w=add3(x,z,Y[i])
            Eupdates[0]+=w@H2[i];Eupdates[1]+=w@H2[i] if p2(h) else var3(Y[i])@H2[i]
            if not p2(h):Eupdates[0]+=var3(z)@H2[i]
        if P.has_time and c[i]!=0:
            z=h*c[i];g=G[i]@vals[i][1];g2=float(g@g);pw=p2(h)or p2(c[i])
            w=add3(t,z,times[i])
            Eupdates[0]+=g2*w;Eupdates[1]+=g2*(w if pw else var3(times[i]))
            if not pw:Eupdates[0]+=g2*var3(z)
    r,v=row_both(b,k);z=h*r
    Erows+=h*h*np.sum(v,axis=2)
    incExtra=np.zeros(3)if p2(h)else np.sum(var3(z),axis=1)
    w=np.sum(add3(x,z,x+z),axis=1)
    stateExtra=[incExtra+w,w if p2(h)else np.sum(var3(x+z),axis=1)]
    scores=[]
    for pol in range(4):
        ss=pol&1;su=(pol>>1)&1
        e=base+Erows[ss]+Eupdates[su]
        aa=np.sqrt(np.maximum(0,e+incExtra))/dn
        bb=np.sqrt(np.maximum(0,e+stateExtra[su]))/yn
        scores.append([static_score(T,pol,h),np.stack((aa,bb),axis=1).tolist()])
    return scores
