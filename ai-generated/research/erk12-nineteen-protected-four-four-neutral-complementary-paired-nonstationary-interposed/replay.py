"""Fixed-clock padded resultants for the nonstationary P/q/q tail."""

from itertools import permutations
from math import isqrt


def replay(prime, expected=None):
    assert all(prime % n for n in range(2, isqrt(prime)+1))
    assert prime > 13 and 132 % prime
    def div(a,b):
        return a*pow(b % prime,-1,prime) % prime
    def trim(f):
        f=[a % prime for a in f]
        while f and not f[-1]:
            f.pop()
        return f
    def add(*fs):
        out=[0]*max(map(len,fs))
        for f in fs:
            for i,a in enumerate(f):
                out[i]+=a
        return trim(out)
    def scale(f,k):
        return trim([k*a for a in f])
    def multiply(f,g):
        if not f or not g:
            return []
        out=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                out[i+j]+=a*b
        return trim(out)
    def prod(*fs):
        out=[1]
        for f in fs:
            out=multiply(out,f)
        return out
    def value(f,x):
        out=0
        for a in f[::-1]:
            out=(out*x+a)%prime
        return out
    def primitive(f,x):
        return sum(div(a,j+1)*pow(x,j+1,prime)
                   for j,a in enumerate(f))%prime
    def determinant(M):
        answer=1
        for j in range(len(M)):
            k=next((i for i in range(j,len(M)) if M[i][j]%prime),None)
            if k is None:
                return 0
            if k!=j:
                M[k],M[j]=M[j],M[k]
                answer=-answer
            pivot=M[j][j]
            answer=answer*pivot%prime
            for i in range(j+1,len(M)):
                f=div(M[i][j],pivot)
                for h in range(j+1,len(M)):
                    M[i][h]=(M[i][h]-f*M[j][h])%prime
        return answer%prime
    def padded(f,g,m,n):
        assert len(f)<=m+1 and len(g)<=n+1
        M=[[0]*(m+n) for _ in range(m+n)]
        for i in range(n):
            M[i][i:i+len(f)]=f
        for i in range(m):
            M[n+i][i:i+len(g)]=g
        return determinant(M)
    roots=[x for x in range(prime)
           if (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%prime==0]
    assert len(roots)==5 and all(x not in (0,1) for x in roots)
    nodes=[0]+roots+[1]
    def unscaled_cardinal(x):
        return prod(*([-y,1] for y in nodes if y!=x))
    card={x:scale(unscaled_cardinal(x),div(1,value(unscaled_cardinal(x),x)))
          for x in nodes}
    b={x:primitive(card[x],1) for x in nodes}
    assert all(b.values())
    F=prod(*([-x,1] for x in nodes if x!=1))
    G={x:primitive(F,x) for x in roots}
    assert all(G.values())
    results=[1,1]
    count=0
    degrees={}
    for a,q,c,d,e in permutations(roots):
        x,y,v,t,s=1-e,1-d,1-c,1-q,1-a
        Fa=prod(*([-u,1] for u in nodes if u not in (a,1)))
        def A(i):
            return div(primitive(Fa,i)-div(G[i]*primitive(Fa,a),G[a]),value(Fa,a))
        Kq,Kc,Kd,Ke=A(q),A(c),A(d),A(e)
        assert all((Kq,Kc,Kd,Ke))
        def J_i(i,u):
            return primitive(card[i],u)
        def first(i):
            return (J_i(i,c)-div(G[c]*J_i(i,a),G[a]))%prime
        def second(i):
            fit=(div(J_i(i,a)*(q-c),G[a]*(a-c))+
                 div(J_i(i,c)*(q-a),G[c]*(c-a)))
            return (J_i(i,q)-G[q]*fit)%prime
        U=[1,1]
        X=[x,3*y-2*x]
        UX=prod(U,X)
        D=[1,div(2*(y-x),x),div(2*y,x)]
        N=[0,-y,2*y]
        Wt=add(scale(D,t),scale(N,-1))
        J=[0,div(y*y,x),div(y*y,x)]
        Gamma=div(b[q]*t*t,2)
        Bd=div(b[d]*y*y*Kd,2)
        Be=div(b[e]*x*x*Ke,2)
        C=scale(add(scale(U,Bd*(y-t)*y),scale(X,Be*(x-t))),
                div(2,Kc*(v-t)))
        Q=scale(add(scale(U,Bd*(y-v)*y),scale(X,Be*(x-v))),div(2,t-v))
        f=add(scale(prod(C,UX),first(q)*Kq),
              scale(prod(Q,UX),-div(first(c)*(t-y)*(t-x),(v-y)*(v-x))),
              scale(prod(Q,C,X),div(first(d)*(t-v)*(t-x),(y-v)*(y-x)*b[d]*y**3)),
              scale(prod(Q,C,U),div(first(e)*(t-v)*(t-y),(x-v)*(x-y)*b[e]*x*x)))
        B=add(scale(UX,second(q)*Kq),
              scale(prod(Q,X),div(second(d)*(t-x),(y-x)*b[d]*y**3)),
              scale(prod(Q,U),div(second(e)*(t-y),(x-y)*b[e]*x*x)))
        N2=add(scale(Wt,Gamma),scale(J,-b[q]*t*(t-x)))
        R2=scale(add(scale(N,div(t,3)),scale(D,-div(t*t,4)),
                     scale(J,div(2*t-3*x,3))),Gamma)
        Lv=div((t-y)*(t-x),(v-y)*(v-x))
        de=add(scale(UX,-Lv*second(c)),
               scale(prod(C,X),div(second(d)*(t-y)*(t-x),(y-v)*(y-x)*b[d]*y**3)),
               scale(prod(C,U),div(second(e)*(t-x)*(t-y),(x-v)*(x-y)*b[e]*x*x)))
        contact_gain=div(G[q]*(q-a),G[c]*(c-a))
        Hg=add(prod(C,B),scale(f,contact_gain))
        j2=scale([0,-2*x,3*x-2*y,2*(x-y)],div(y,8*x))
        a3=scale([0,-x*x+8*x*y,x*x-23*x*y+24*y*y,2*x*x-22*x*y+24*y*y],
                 div(y,24*x))
        def F3(t0):
            return add(a3,scale(prod([div(t0,8),div(y*y,4*x)],UX),-1),scale(j2,x+y-t0))
        Wv=add(scale(D,v),scale(N,-1))
        C2=add(scale(add(scale(Wv,b[c]*v*v),C),div(1,2)),scale(J,-b[c]*v*(v-x)))
        pbase=add(scale(N,div(v,6)),scale(J,div(2*v-3*x,6)),scale(D,-div(v*v,8)))
        R1=add(scale(prod(N2,de),-div(1,Lv)),scale(prod(pbase,UX),b[c]*v*v),prod(C,F3(v)))
        R2gate=add(prod(N2,Hg),prod(C2,f),prod(C,Q,F3(t)),scale(prod(R2,C,UX),Kq))
        assert len(de)<=3 and len(Hg)<=4 and len(R1)<=4 and len(R2gate)<=6
        steps=(len(de)-1,len(Hg)-1,len(R1)-1,len(R2gate)-1)
        degrees[steps]=degrees.get(steps,0)+1
        two=(padded(de,Hg,2,3),padded(R1,R2gate,3,5))
        assert all(two), (prime,a,q,c,d,e,two,steps,de,Hg,R1,R2gate)
        results=[x*y%prime for x,y in zip(results,two)]
        count+=1
    assert count==120
    if expected is not None:
        assert tuple(results)==expected
    print(f"EXACT nonstationary interposed {prime}: {count} each, Sylvester products {tuple(results)}, degrees {degrees}")


if __name__=="__main__":
    for p, expected in ((479,(436,370)), (653,(628,287)),
                        (1373,(384,602)), (2029,(1965,417))):
        replay(p, expected)
