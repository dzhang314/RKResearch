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
        x,y,v,t=1-e,1-d,1-c,1-q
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
        Y=[y,-1]; X=[x,-1]; Z=[0,1]; Tz=[t,-1]
        pz=prod(Y,X)
        pt=(t-x)*(t-y)%prime
        tau=div(-t,3*y-2*t)
        chi=div(y*(3*x-2*t),x*(3*y-2*t))
        Gamma=div(b[q]*t*t,2)
        Bd=div(b[d]*y*y*Kd,2*chi)
        Be=div(b[e]*x*x*Ke,2)
        C=scale(add(scale(Y,Bd*(y-t)),scale(X,Be*(x-t))),div(2,Kc*(v-t)))
        Q=scale(add(scale(Y,Bd*(y-v)),scale(X,Be*(x-v))),div(2,t-v))
        f=add(scale(prod(C,pz),first(q)*Kq),
              scale(prod(Q,pz),-div(first(c)*pt,(v-y)*(v-x))),
              scale(prod(Q,C,X),div(first(d)*(t-v)*(t-x)*chi,(y-v)*(y-x)*b[d]*y*y)),
              scale(prod(Q,C,Y),div(first(e)*(t-v)*(t-y),(x-v)*(x-y)*b[e]*x*x)))
        B=add(scale(pz,second(q)*Kq),
              scale(prod(Q,X),div(second(d)*(t-x)*chi,(y-x)*b[d]*y*y)),
              scale(prod(Q,Y),div(second(e)*(t-y),(x-y)*b[e]*x*x)))
        m=div(-3*x,3*x-2*t)
        CA=div(b[q]*x*t*t,3*x-2*t)
        Gd=div(-t*y,3*x-2*t)
        CB=(Gamma*t-Gd*b[q]*t*(t-x))%prime
        psi=div(CB,CA)
        L0=div(tau*y*y,4*x)
        rH=Gamma*(Gd*div(2*t-3*x,3)-div(t*t,4))%prime
        E=[-tau*div(2*y-3*x,3),div(1,3)+tau*div(2*y-3*x,3*x)]
        B0=scale(add([-tau*x+div(x,2),tau],scale(add(E,[-div(x,2)]),-m)),div(1,CA))
        g0=add(scale(B0,CB),scale(add(E,[-div(x,2)]),Gd),
               [L0*x,-L0,-div(1,8)])
        gI=prod(Q,g0)
        gR=add(scale(Q,value(g0,t)),scale(Tz,rH*Kq))
        Wcomb=add(prod(Q,add(scale(pz,value(B0,t)),scale(B0,-pt))),scale(prod(Tz,B),-1))
        # A single compatibility; delete the literal p(z) unit for raw-first.
        Rfirst=add(scale(prod([-psi,div(1,2)],Wcomb),CA),
                   scale(add(scale(gI,pt),scale(prod(pz,gR),-1)),-1))
        Ifirst=add(scale(Wcomb,CA*pt*(div(t,2)-psi)),
                   scale(add(prod(pz,gR),scale(gI,-pt)),pt))
        assert len(f)<=4 and len(Ifirst)<=4 and len(Rfirst)<=5
        steps=(len(f)-1,len(Ifirst)-1,len(Rfirst)-1)
        degrees[steps]=degrees.get(steps,0)+1
        two=(padded(f,Ifirst,3,3),padded(f,Rfirst,3,4))
        assert all(two), (prime,a,q,c,d,e,two,steps,f,Ifirst,Rfirst)
        results=[x*y%prime for x,y in zip(results,two)]
        count+=1
    assert count==120
    if expected is not None:
        assert tuple(results)==expected
    print(f"EXACT honest Q16 P13 {prime}: {count} each, Sylvester products {tuple(results)}, degrees {degrees}")


if __name__=="__main__":
    for p, expected in ((479,(313,247)), (653,(341,568)),
                        (1373,(556,253)), (2029,(1703,344))):
        replay(p, expected)
