"""Literal five-row matrices and skipped edges. Does not assume a maximum word is nonzero."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def plus(v,w,c=1):return [a+c*b for a,b in zip(v,w)]
def mul(v,w):return [a*b for a,b in zip(v,w)]
def chk(g,u,v,a,b,skip0,skip1,t,delta):
    D=5; Z=lambda:[[F(0)]*D for _ in range(D)]
    N=Z();N[1][0],N[2][0]=u,v
    Y,Z2=a*u+b*v,a*u*u+b*v*v
    if not Y:
        assert Z2 and a and b
        return 'impossible-zero-feed'
    h2=2*Z2/Y
    N[3][:3]=[h2-a-b,a,b]
    h3=3*h2/2+delta
    N[4][:4]=[h3-skip0-skip1-t,skip0,skip1,t]
    # Build A and C independently from the literal physical matrix, not the formulas.
    A=[[w+(g if j==i else 0) for j,w in enumerate(row)] for i,row in enumerate(N)]
    one=[F(1)]*D;c=mv(A,one);h=[x-g for x in c]
    assert h==[0,u,v,h2,h3]
    def R(x):
        ax=mv(A,x)
        return plus(plus(mul(c,ax),mv(A,mul(c,x)),-1),mv(A,ax),-1)
    actual=plus(mv(A,R(h)),R(mv(A,h)),-1)
    Nh=mv(N,h);NNh=mv(N,Nh)
    strict=plus(plus([2*x for x in mv(N,mul(h,Nh))],mv(N,mv(N,mul(h,h))),-1),mul(h,NNh),-1)
    assert actual==strict
    assert Nh[3]==Y and mv(N,mul(h,h))[3]==Z2 and 2*Z2==h2*Y
    assert actual==[0,0,0,0,t*((2*h2-h3)*Y-Z2)]
    assert actual[-1]==-delta*t*Y
    V=[one,h,[f*(f-u) for f in h],Nh]
    for j,x in enumerate(V):
        assert all(x[i]==0 for i in range(j)) and x[j]
        rx=R(x);assert all(rx[i]==0 for i in range(j)) and rx[j]==-g*g*x[j]
    return ('one' if not a or not b else 'two',bool(h2),bool(delta),bool(t))
def main():
    counts=Counter()
    for g,u,v,a,b,j in product([-1,2],[-2,1,2],[-1,1,2],[-2,0,1,2],[-2,0,1,2],range(3)):
        if u==v or not (a or b):continue
        t=[1,-2,0][j];delta=[0,3,1][j]
        counts[chk(*map(F,[g,u,v,a,b,3-j,-1-j,t,delta]))]+=1
    total=sum(counts.values());bad=counts['impossible-zero-feed']
    n1=sum(n for k,n in counts.items() if isinstance(k,tuple) and k[0]=='one')
    z2=sum(n for k,n in counts.items() if isinstance(k,tuple) and not k[1])
    zt=sum(n for k,n in counts.items() if isinstance(k,tuple) and not k[3])
    extended=sum(n for k,n in counts.items() if isinstance(k,tuple) and not k[2] and k[3])
    assert bad and n1 and z2 and zt and extended
    print('literal five-row stencils:',total,'including',bad,'impossible zero-feed gates')
    print('single-tap stencils:',n1,'zero middle shifts:',z2,'inactive receiver tap:',zt)
    print('nonzero-tap true mean:',extended,'remaining nonzero residuals:',total-bad-zt-extended)
    print('four ordinary Volterra pivots and complete physical/strict quartic columns: exact')
if __name__=='__main__':main()
