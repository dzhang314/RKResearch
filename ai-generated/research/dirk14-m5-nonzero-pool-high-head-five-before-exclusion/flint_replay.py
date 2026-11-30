from flint import nmod_poly as P, nmod_mpoly_ctx as CTX
from itertools import permutations
from math import prod
D=[1,-27,225,-825,1485,-1287,429]
def setup(p,t,A,roots):
    x=P([0,1],p);D0=P(D,p);G=x*D0
    rs=[r for r in roots if r not in (t,A)]
    pb=(D0//((x-t)*(x-A)))*pow(429,-1,p)
    cards=[];weights=[]
    for r in rs:
        q=pb//(x-r)
        Gq=G//(x-r)
        zeta=Gq.integral()(A)/Gq(r)
        cards.append(q/q(r))
        weights.append(int(zeta*pb.derivative()(r)*(r-t)))
    return pb,rs,cards,weights
def pol(p,t,A,roots,c,d):
    pb,rs,cards,W=setup(p,t,A,roots)
    zero=c*0;one=zero+1
    x=[zero,one]
    def pt(a):
        a=list(a)
        while a and a[-1].is_zero():a.pop()
        return a
    def norm(a):return pt(zero+int(x) for x in a)
    def scale(a,k):return pt(x*k for x in a)
    def add(a,b):
        return pt((a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero) for i in range(max(len(a),len(b))))
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):
        if not a or not b:return []
        q=[zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):q[i+j]=q[i+j]+x*y
        return pt(q)
    def ev(a,z):
        r=zero
        for v in reversed(a):r=r*z+v
        return r
    def dv(a,b):
        a=list(a);q=[zero]*max(0,(len(a)-len(b)+1)); bv=b[-1]
        assert (bv.degree()==0 if isinstance(bv,P) else bv.is_constant())
        # inverse of the modular constant, compatible with both polynomial backends
        if isinstance(bv,P): iv=pow(int(bv[0]),-1,p)
        else:iv=pow(int(bv.coeffs()[0]),-1,p)
        for j in range(len(q)-1,-1,-1):
            s=a[j+len(b)-1]*iv;q[j]=s
            for i,v in enumerate(b):a[j+i]=a[j+i]-s*v
        return pt(q),pt(a)
    def integ(a):return [zero]+[r*pow(j+1,-1,p) for j,r in enumerate(a)]
    def rootsR(c,d):
        Q=norm(pb.coeffs())
        for r,q,w in zip(rs,cards,W):
            Q=add(Q,scale(norm(q.coeffs()),(c+d*r)*pow(w,-1,p)))
        return Q
    return pb,rs,cards,W,zero,one,x,pt,norm,scale,add,sub,mul,ev,dv,integ,rootsR
def branch(p,t,A,roots,origin):
    if origin:
        var=P([0,1],p);zero=P([],p);one=P([1],p)
        init=pol(p,t,A,roots,var,zero)
        base,asu=init[-1](zero,zero),init[-1](one,zero)
        av=init[-1](zero,one)
        w=int((asu[0]-base[0])[0])
        assert w,(p,t,A,'origin pivot')
        co=-(base[0]+var*(av[0]-base[0]))*pow(w,-1,p)
        c,d=co,var
    else:
        ctx=CTX.get(('c','d'),p)
        c,d=ctx.gens()
    pb,rs,cards,W,zero,one,x,pt,norm,scale,add,sub,mul,ev,dv,integ,rootsR=pol(p,t,A,roots,c,d)
    U=rootsR(c,d);P0=norm([429*a for a in pb.coeffs()])
    L=[c+d*r for r in rs];big=prod(L,start=one)
    I=[]
    for k,(q,w) in enumerate(zip(cards,W)):
        assert not L[k].is_zero()
        I=add(I,scale(norm(q.coeffs()),prod(L[:k]+L[k+1:],start=one)*w))
    J,R=dv(sub(mul(U,I),[big]),P0)
    assert not R
    J=scale(J,-1)
    th=[zero-t,one]
    if origin:
        assert U[0].is_zero()
        U=U[1:]
        _,Pu=dv(P0,U)
        s1=mul(mul(x,th),U); s2=mul(mul(x,th),Pu)
        j1,j2=integ(s1),integ(s2)
        _,r1=dv(mul(j1,J),U)
        _,r2q=dv(mul(j2[1:],J),U)
        r2=mul(x,r2q)
        condA=ev(r1,zero)
        condB=ev(j1,t)*ev(r2,t)-ev(j2,t)*ev(r1,t)
        return condA,condB,big,U[0]
    s1=mul(mul(x,th),U)
    s2=mul(th,sub(scale(P0,U[0]),scale(U,P0[0])))
    s3=mul(mul(x,th),sub(P0,scale(U,429)))
    Jset=[integ(s) for s in [s1,s2,s3]]
    Rs=[dv(mul(s,J),U)[1] for s in Jset]
    C0=Rs[1][3] if len(Rs[1])>=4 else zero
    AB=[(ev(a,t),ev(b,t)) for a,b in zip(Jset,Rs)]
    from itertools import combinations
    minors=[a*d-b*c for (a,b),(c,d) in combinations(AB,2)]
    guard=big*U[0]*ev(U,t)
    return C0,minors[1],ev(U,t)
if __name__=='__main__':
    EXPECT={1237:(428,817),1361:(399,579),202751:(77118,99098),202987:(174744,56917)}
    for p,(e1,e2) in EXPECT.items():
        roots=sorted(int(-q[0]/q[1]) for q,m in P(D,p).factor()[1] if m==1 and q.degree()==1)
        assert len(roots)==6 and P(D,p).gcd(P(D,p).derivative()).degree()==0
        r1=r2=1;count=0
        for t,A in permutations(roots,2):
            a,b,_,_=branch(p,t,A,roots,True)
            assert (a.degree(),b.degree(),a.gcd(b).degree())==(5,7,0)
            v=int(a.resultant(b));assert v!=0
            r2=r2*v%p
            a,b,g=branch(p,t,A,roots,False)
            assert (b%g).is_zero()
            b=b//g
            assert a.total_degree()==b.total_degree()==4
            assert all(sum(k)==4 for k in a.to_dict()) and all(sum(k)==4 for k in b.to_dict())
            R=a.resultant(b,'c').to_dict()
            assert set(R)=={(0,16)} and int(R[(0,16)])!=0
            assert int(a.to_dict().get((4,0),0))!=0 or int(b.to_dict().get((4,0),0))!=0
            r1=r1*int(R[(0,16)])%p;count+=1
        assert count==30 and (r1,r2)==(e1,e2),(p,r1,r2)
        print(f"FLINT {p}: all {count} pairs; scaled projective / affine resultants {r1},{r2}.")
