"""Two split-prime exact receipts. No unknown tableau entry is reduced."""
import itertools
import sympy as s

def compute(l,p,labs):
    div=lambda a,b:a*pow(b%l,-1,l)%l
    def poly(xs):
        f=[1]
        for z in xs:
            n=[0]*(len(f)+1)
            for i,v in enumerate(f):
                n[i]-=v*z; n[i+1]+=v
            f=[a%l for a in n]
        return f
    ev=lambda f,t:sum(v*t**i for i,v in enumerate(f))%l
    J=lambda f,t:sum(div(v*t**(i+1),i+1) for i,v in enumerate(f))%l
    def weight(xs,z,t):
        assert len(set(xs))==len(xs) and z in xs
        a=poly([i for i in xs if i!=z]);return div(J(a,t),ev(a,z))
    A=lambda x:462*x**5-1260*x**4+1260*x**3-560*x*x+105*x-6
    B=lambda x:126*x**4-280*x**3+210*x*x-60*x+5
    F=lambda x:84672*x**8-282240*x**7+388080*x**6-287280*x**5+125090*x**4-32760*x**3+5040*x*x-420*x+15
    assert not F(p)%l and B(p)%l and len(set(labs))==5
    al=div(-A(p),B(p))
    assert all(not (A(x)+al*B(x))%l for x in labs)
    assert 0 not in labs and 1 not in labs and p in labs and 2*p%l in labs
    V=[0]+labs
    beta={z:weight(V,z,1) for z in V}
    assert all(beta.values())
    K={z:div(1,beta[z]*ev(poly([e for e in labs+[1] if e!=z]),z)) for z in labs}
    rest=[z for z in labs if z not in (p,2*p%l)]
    reverses=[];polys=[]
    Y=s.symbols('Y')
    for U,E,Q in itertools.permutations(rest):
        ys=[1,2,2,div(Q,p),div(E,p)];ll=[1,1,0,1,1];c=ys[3];e=ys[4]
        rr=[div(1,2),-2,1,div(c*c*(2-c),2)]
        kk=[K[p],K[2*p%l],0,K[Q],K[E]]
        prefix=[[],[4],[-div(4,3),div(1,6)],[div(c*c*(c-1),3),div(c*c*(c-1),12),(1-c)*rr[3]]]
        for i in range(4):
            dot=lambda col:sum(a*v for a,v in zip(prefix[i],col))%l
            S=lambda j:[ys[k]**j*ll[k] for k in range(4)]
            assert (dot(S(1))-div(ys[i]**2*ll[i],2)+rr[i])%l==0
            assert (dot(S(2))-div(ys[i]**3*ll[i],3)+div(2*rr[i],3))%l==0
            assert (dot(S(3))-div(ys[i]**4*ll[i],4)-div((ys[i]-2)*rr[i],2))%l==0
            assert (dot(rr)-(1-ys[i])*rr[i])%l==0
        cal=s.Matrix([[rr[i]*ys[i]**j%l for j in range(3)]+[kk[i]] for i in range(4)])
        assert int(cal.det())%l
        def fit(col,model):
            rhs=[(sum(a*col[j]for j,a in enumerate(prefix[i]))-model[i])%l for i in range(4)]
            return [int(z)%l for z in cal.inv_mod(l)*s.Matrix(rhs)]
        pow4=[ys[i]**4*ll[i]%l for i in range(4)];yr=[ys[i]*rr[i]%l for i in range(4)]
        a=fit(pow4,[div(ys[i]**5*ll[i],5) for i in range(4)]);d=fit(yr,[0]*4)
        bounds=[[ys[i]**j*ll[i] for i in range(4)] for j in [1,2,3]]+[rr,pow4,yr]
        def ev2(a,z):return a[0]+a[1]*z+a[2]*z*z
        last=[1,div(2,3),-div(e-2,2),e-1,-ev2(a,e),-ev2(d,e)]
        rhs=[div(e*e,2),div(e**3,3),div(e**4,4),0,div(e**5,5)+a[3]*kk[4],d[3]*kk[4]]
        mat=s.Matrix([[v%l for v in bounds[i]+[last[i],rhs[i]]] for i in range(6)])
        bad=int(mat.det())%l
        assert bad
        reverses.append((int(cal.det())%l,bad))
        last=[1,div(2,3),-(Y-2)*div(1,2),Y-1,-ev2(a,Y),-ev2(d,Y)]
        mat=s.Matrix([[(v%l)for v in bounds[i]]+[last[i]] for i in range(6)])
        minors=[s.Poly(mat[list(I),:].det(),Y,modulus=l) for I in itertools.combinations(range(6),5)]
        lin=s.Poly(Y-2,Y,modulus=l)
        reduced=[]
        for m in minors:
            assert m.degree()<=2
            q0,rem=m.div(lin)
            assert rem.is_zero and q0.degree()<=1
            reduced.append([int(q0.nth(i))%l for i in (0,1)])
        witnesses=[(i,j,(a0*b1-a1*b0)%l)
                   for i,(a0,a1) in enumerate(reduced)
                   for j,(b0,b1) in enumerate(reduced) if i<j and (a0*b1-a1*b0)%l]
        assert witnesses
        polys.append((Q,witnesses[0]))
    print(l,p,"reverse",reverses)
    print("independent reduced linear-minor witnesses",polys)
if __name__=='__main__':
    compute(181,165,[9,36,149,165,172])
    compute(227,89,[5,78,89,178,182])
