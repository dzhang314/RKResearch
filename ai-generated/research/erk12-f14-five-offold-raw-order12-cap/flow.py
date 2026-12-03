"""Exact strict four-slot flow for the genuinely two-dimensional F14 raw chart."""
def mul(p,q):
    r=[p[0]*0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return r
def nodal(c,o):
    p=[o]
    for a in c:p=mul(p,[-a,o])
    return p
def val(p,x):
    y=x*0
    for a in p[::-1]:y=x*y+a
    return y
def I(p,x,o):
    return val([o*0]+[a/(j+1) for j,a in enumerate(p)],x)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def flow(T,tau,o,ff=lambda x:x):
    a,b,c,d=T;z=o*0
    U=[o]
    for k in range(2,5):U.append(ff(U[-1]*k*tau*a/(1+k*tau)))
    return from_moments(T,tau,U,o,ff)

def from_moments(T,tau,U,o,ff=lambda x:x):
    a,b,c,d=T;z=o*0
    P=[nodal(T[:i]+T[i+1:],o)for i in range(4)]
    dp=[val(f,t)for f,t in zip(P,T)]
    u=[ff(dot(p,U)/(q*t))for p,q,t in zip(P,dp,T)]
    M5=ff(dot(u,[q**5 for q in T]))
    eps=ff(40*(tau*(a*U[3]-M5)-M5/5)/13)
    e=[ff(-d*d*u[3]*dp[3]/(2*s))for s in dp]
    E=[ff(x/y)for x,y in zip(e,u)]
    q=[ff(t*t*x/2+f)for t,x,f in zip(T,u,e)]
    r=[ff(t*tau*(a-t)*x)for t,x in zip(T,u)]
    rb=ff((d*q[2]-c**3*u[2]/3)/e[2])
    beta=ff((rb-2*d/3)/(d-c))
    rb=ff(2*d/3+beta*(d-b))
    cb=ff((b**3*u[1]/3+rb*e[1]-d*q[1])/(c-d))
    db=ff(q[1]-cb)
    dc=q[2]
    ba=r[1]
    ca=ff(r[2]-cb)
    da=ff(r[3]-db-dc)
    # Sign is for eta NK, because K_i=(1-gamma-T_i)*v_i.
    key=ff((a-b)*(E[2]*cb/c+E[3]*db/d)+(a-c)*E[3]*dc/d)
    W=[[z]*4,[ba,z,z,z],[ca,cb,z,z],[da,db,dc,z]]
    return key,dict(U=U+[M5],u=u,e=e,E=E,q=q,r=r,W=W,beta=beta,eps=eps)

def ordinary(T,tau,o,ff=lambda x:x):
    K,F=flow(T,tau,o,ff)
    U,u,e,E,q,r,W,beta=map(F.get,["U","u","e","E","q","r","W","beta"])
    d=T[-1];a=T[0]
    for i in range(4):
        assert ff(sum(W[j][i]for j in range(4))-q[i])==0
        assert ff(sum(W[i])-r[i])==0
        rr=2*d/3+beta*(d-T[i])
        assert ff(sum(T[j]*W[j][i]for j in range(4))-T[i]**3*u[i]/3-rr*e[i])==0
    for k in (1,2,3):
        assert ff(tau*(a*U[k-1]-U[k])-U[k]/(k+1))==0
    assert ff(K-sum(E[j]/T[j]*W[j][i]*(a-T[i])for j in range(4)for i in range(j)))==0
    return K,F
