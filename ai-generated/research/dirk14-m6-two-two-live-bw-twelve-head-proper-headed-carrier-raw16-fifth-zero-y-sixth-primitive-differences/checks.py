"""Exact signed controls for the actual-prefix cancellation and primitive quotients."""
from fractions import Fraction as F
from random import Random
import sys
direct=len(sys.argv)>1 and sys.argv[1]=="direct"
zero=(F(0),); one=(F(1),); X=(F(0),F(1))

def cut(c):
    a=list(map(F,c))
    while len(a)>1 and not a[-1]:a.pop()
    return tuple(a)
def add(*ps):
    return cut(sum(p[i] if i<len(p) else 0 for p in ps) for i in range(max(map(len,ps))))
def ev(p,x):
    out=F(0)
    for a in reversed(p):out=out*x+a
    return out
def mul(p,q):
    out=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return cut(out)
def times(c,p):return cut(c*a for a in p)
def sub(p,q):return add(p,times(-1,q))
def I(p):return cut([0]+[a/(i+1) for i,a in enumerate(p)])
def fromroots(ss):
    p=one
    for s in ss:p=mul(p,(-s,F(1)))
    return p
def quo(p,q):
    p=list(p); s=[F(0)]*max(1,len(p)-len(q)+1)
    for j in range(len(p)-len(q),-1,-1):
        s[j]=b=p[j+len(q)-1]/q[-1]
        for k,a in enumerate(q):p[j+k]-=a*b
    assert not any(p)
    return cut(s)
def ip(ss,aa):
    if direct:
        p=zero
        for i,s in enumerate(ss):
            b=fromroots(ss[:i])
            p=add(p,times((aa[i]-ev(p,s))/ev(b,s),b))
        return p
    ans=zero
    for i,s in enumerate(ss):
        b=fromroots(ss[:i]+ss[i+1:])
        ans=add(ans,times(aa[i]/ev(b,s),b))
    return ans

def main():
    rng=Random(140613)
    def rr():
        a=rng.choice([i for i in range(-17,18) if i])
        return F(a,rng.randrange(1,8))
    count=0
    for _ in range(128):
        raw=rng.sample([i for i in range(-12,13) if i and i!=1],5)
        x,y,u,v,z=map(F,raw)
        ss=[F(1),y,u,v]
        xs=[F(0),F(1),x,y,u,v,z]
        B=[rr() for _ in ss]
        Bs=[F(0),B[0],rr(),B[1],B[2],B[3],rr()]
        beta=[rr() for _ in xs]
        U=[F(0),F(0),rr(),F(0),F(0),F(0),F(0)]
        lr=[a*b for a,b in zip(beta,Bs)]
        T=[[rr() if j<=i else F(0) for j in range(7)] for i in range(7)]
        if direct:
            f=mul(X,ip(ss,[a/s for a,s in zip(B,ss)]))
        else:
            f=ip([F(0)]+ss,[F(0)]+B)
        Qs=(one,X,mul(X,X))
        pm=[]
        for k,Q in enumerate(Qs):
            H=mul(f,Q)
            P1=I(H)
            pm.append(ip(ss,[-ev(P1,s)/b for s,b in zip(ss,B)]))
            kU=ev(Q,x)*(beta[2]*ev(f,x)-lr[2])/U[2]
            D=[a*ev(H,s)-b*ev(Q,s)-kU*c for s,a,b,c in zip(xs,beta,lr,U)]
            assert D[:6]==[0]*6
            row=[sum(a*b for a,b in zip(t,D)) for t in T]
            assert row[:6]==[0]*6 and row[6]==T[6][6]*beta[6]*ev(Q,z)*(ev(f,z)-Bs[6])
        P=fromroots([F(0)]+ss)
        IP=I(P); I2P=I(IP); If=I(f); I2f=I(If); I3f=I(I2f)
        q0,q1,q2=pm
        if direct:
            hull=fromroots(ss)
            ws=[]; vs=[]; ps=[]; c0=c1=c2=c3=F(0)
            for i,(s,b) in enumerate(zip(ss,B)):
                d=b*ev(fromroots(ss[:i]+ss[i+1:]),s)
                c0+=ev(If,s)/d
                c1+=ev(I2f,s)/d-s*ev(If,s)/(2*d)
                c2+=ev(If,s)/(2*d)
                c3+=ev(IP,s)/d
                ws.append(ev(I2f,s)/b); vs.append(ev(I3f,s)/b); ps.append(ev(I2P,s)/b)
            W=add(ip(ss,ws),times(c0,hull))
            V=add(ip(ss,vs),mul((c1,c2),hull))
            VP=add(ip(ss,ps),times(c3,hull))
            assert W==sub(q1,mul(X,q0))
            assert V==times(F(-1,2),add(q2,times(-2,mul(X,q1)),mul(mul(X,X),q0)))
        else:
            W=sub(q1,mul(X,q0))
            V=times(F(-1,2),add(q2,times(-2,mul(X,q1)),mul(mul(X,X),q0)))
            p6=mul(P,(-x,F(1))); I6=I(p6)
            psi=ip(ss,[-ev(I6,s)/b for s,b in zip(ss,B)])
            tau=ip(ss,[ev(IP,s)/b for s,b in zip(ss,B)])
            VP=add(psi,mul((-x,F(1)),tau))
        assert sub(mul(X,If),I(mul(X,f)))==I2f
        assert add(I(mul(mul(X,X),f)),times(-2,mul(X,I(mul(X,f)))),mul(mul(X,X),If))==times(2,I3f)
        for s,b in zip(ss,B):
            assert b*ev(W,s)==ev(I2f,s)
            assert b*ev(V,s)==ev(I3f,s)
            assert b*ev(VP,s)==ev(I2P,s)
        assert VP!=zero
        Div=mul(mul(X,X),P)
        for H,k in zip((sub(mul(I2P,W),mul(I2f,VP)),sub(mul(I2P,V),mul(I3f,VP)),sub(mul(I2f,V),mul(I3f,W))),(4,5,4)):
            d=quo(H,Div)
            assert len(d)<=k+1 and mul(Div,d)==H
            count+=1
    print("128 signed literal triangular control prefixes; true diagonal factor retained.")
    print(f"{count} exact divisions: two paid primitive differences give quartic/quintic/quartic, no bracket division.")
    print("Original characteristic-zero coefficient argument permits a finite restriction only with the stated guards.")
if __name__=="__main__":main()
