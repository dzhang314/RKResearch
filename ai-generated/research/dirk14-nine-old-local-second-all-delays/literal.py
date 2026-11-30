"""A fixed six-row physical control for the zero-pooled D2 obstruction."""
from sympy import Matrix, Poly, Rational as Q, expand, interpolate, symbols
Y = symbols("Y")


def row(xs, ys):
    return list(Matrix([[t**j for t in xs] for j in range(len(xs))]).inv()*Matrix(ys))


def moment(q, xs, j):
    return sum(a*t**j for a,t in zip(q,xs))


def mark(q, xs, p, j):
    return sum(a*h*t**j for a,t,h in zip(q,xs,p))


def fit(xs, values):
    return Poly(interpolate(list(zip(xs,values)),Y),Y)


def verify():
    r,u=Q(1,2),Q(-1,3)
    d0=r*r-4*r*u+u*u
    z=-r*u*(r+u)/d0
    assert z==Q(1,37)
    hr=r**3/6
    hu=u**3*(u-2*r)/(6*(r-2*u))
    hz=-r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(6*d0**4)
    xs,p=[Q(0),r,u,z],[Q(0),hr,hu,hz]
    A=[[Q(0)],row(xs[:2],[r,r*r/2]),
       row(xs[:3],[u,u*u/2,u**3/3+hu]),
       row(xs[:3],[z,z*z/2,z**3/3+hz])+[Q(0)]]
    L=[Poly(1,Y),Poly(3*r/2,Y)]
    L.append(fit(xs[1:3],[(moment(A[i],xs,4)-xs[i]**5/5)/p[i] for i in (1,2)]))
    L.append(fit(xs[1:],[(moment(A[i],xs,5)-xs[i]**6/6)/p[i] for i in (1,2,3)]))
    V=[fit(xs[1:3],[mark(A[i],xs,p,0)/p[i] for i in (1,2)]),
       fit(xs[1:],[mark(A[i],xs,p,1)/p[i] for i in (1,2,3)])]
    assert [P.degree() for P in L]==[0,0,1,2]
    assert [P.degree() for P in V]==[1,2]
    for i in range(4):
        for j in range(6):
            assert moment(A[i],xs,j)==xs[i]**(j+1)/(j+1)+(p[i]*L[j-2].eval(xs[i]) if j>=2 else 0)
        for j in range(2):
            assert mark(A[i],xs,p,j)==p[i]*V[j].eval(xs[i])

    # Undo the rank-one row gauge, then put back the two actual
    # opposite-weight rows. Both copies are live; their raw g
    # entries agree, so their weighted aggregate cancels.
    k=1/(r-1)
    gamma=Q(1,6)
    physical=[[Q(0)],[Q(1,2),Q(1,2)]]
    for i in range(1,4):
        q=list(A[i])
        q[0]-=k*p[i]*(1-1/r)
        q[1]-=k*p[i]/r
        m=k*p[i]
        if i==1:
            physical.append([q[0],m,q[1]])
            physical.append([Q(1,2),Q(0),Q(0),Q(1,2)])
        else:
            physical.append([q[0],m/2,q[1],m/2,*q[2:]])
    clocks=[Q(0),Q(1),r,Q(1),u,z]
    h=[Q(0),Q(0),hr,Q(0),hu,hz]
    g=[Q(0),gamma,Q(0),gamma,Q(0),Q(0)]
    assert [len(q) for q in physical]==list(range(1,7))
    assert all(p[1:]) and physical[-1][-1]==0
    tests=0
    for q,t,g_t,h_t in zip(physical,clocks,g,h):
        assert sum(a*x for a,x in zip(q,g))==g_t/2+k*gamma*h_t
        tests+=1
        for j in range(6):
            T=(L[j-2].eval(t) if j>=2 else 0) + k*(1-r**(j-1)) if j else 0
            S=(Q(1,2)-Q(1,j+1))/gamma if j else 0
            assert moment(q,clocks,j)==t**(j+1)/(j+1)+g_t*S+h_t*T
            tests+=1
        for j in range(2):
            assert mark(q,clocks,h,j)==h_t*(V[j].eval(t)-k*hr*r**(j-1))
            tests+=1
    assert tests==54
    print(f"{tests} exact physical reads; z={z}, h_z={hz}, actual diagonal zero")


if __name__=="__main__":
    verify()
