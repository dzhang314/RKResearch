"""Complete univariate rows over Z[g] for both finite-ratio charts and both leading-zero charts."""
from fractions import Fraction as Q
from math import comb,factorial,lcm
from flint import fmpz_poly as Z,fmpq_poly as U,fmpz_mpoly_ctx as MC
import hashlib,json

G=Z([0,1]);C=MC.get(('g','x','y'));g,x,y=C.gens()
def profile(t):
    return [2*g*g*t*t*(t-1),-2*g*t*(2*t-1)*(t-2),(t-1)**2*(t-2)]
def shifted_rows(n):
    out=0*g;v=[];P=profile(x);Q=profile(y)
    for j in range(3):
        line=[]
        for k in range(3):
            val=sum((10080*comb(n,i)*factorial(j)*factorial(k)//factorial(i+j+k+1))*(-g)**(n-i)
                    for i in range(n+1))
            assert all((10080*comb(n,i)*factorial(j)*factorial(k))%factorial(i+j+k+1)==0
                       for i in range(n+1))
            out+=P[j]*val*Q[k];line.append(val)
        v.append(line)
    return out
def slices(P):
    return {(j,k):Z([P.to_dict().get((i,j,k),0) for i in range(int(P.degrees()[0])+1)])
            for j in range(int(P.degrees()[1])+1) for k in range(int(P.degrees()[2])+1)}
def shapes(n):
    d=slices(shifted_rows(n));result={}
    power=[{(0,0):1},{(1,0):1},{(2,0):1,(0,1):-2},{(3,0):1,(1,1):-3}]
    for (i,j),v in d.items():
        assert v==d[j,i]
        if i>=j:
            for (a,b),q in power[i-j].items():
                ij=(a,b+j);result[ij]=result.get(ij,Z())+q*v
    assert set(result)=={(i,j) for i in range(4) for j in range(4-i)}
    return result
def head():
    h=profile(x);h[2]*=2
    for i in range(5):h=[-g*h[0]]+[a-g*b for a,b in zip(h,h[1:])]+[h[-1]]
    L=sum((40320//factorial(i+1))*a for i,a in enumerate(h))//2
    return [slices(L)[j,0] for j in range(4)]
def prim(z):return z//(z.content()*(1 if z.leading_coefficient()>0 else -1))
def vadd(r,t):return [x+y for x,y in zip(r,t)]
def vs(z,r):return [z*x for x in r]
def unit(j,n):return [Z([int(i==j)]) for i in range(n)]
def diag(f):
    v=[Z() for _ in range(7)]
    for (i,j),q in f.items():v[i+2*j]+=2**i*q
    return v
def det(r,t,v):
    return r[0]*(t[1]*v[2]-t[2]*v[1])-r[1]*(t[0]*v[2]-t[2]*v[0])+r[2]*(t[0]*v[1]-t[1]*v[0])
def work(emit=True):
    h,a,b,c=head();F={n:shapes(n) for n in [3,2]}
    def ms(r):u,v,w=r;return [-a*v+h*w,c*u-b*v,c*v-b*w]
    def mp(r):u,v,w=r;return [h*v,h*w,c*u-b*v+a*w]
    def mx(r):u,v,w=r;return [-h*w,c*u-a*w,c*v-b*w]
    def mt(r):u,v=r;return [-h*v,b*u-a*v]
    def build(f,kind):
        n=2 if kind=='two' else 3;r=[Z()]*n
        if kind=='sec':
            for (i,j),q in f.items():
                ops=[ms]*i+[mp]*j;r0=unit(0 if not ops else 1 if i else 2,n)
                for fn in ops[1:]:r0=fn(r0)
                r=vadd(r,vs(q*c**(2-max(0,i+j-1)),r0))
        else:
            dv=diag(f)
            for i,q in enumerate(dv):
                steps=max(0,i-(n-1));u=unit(min(i,n-1),n)
                for _ in range(steps):u=(mt if n==2 else mx)(u)
                v=vs(q*(b if n==2 else c)**(7-n-steps),u)
                r=vadd(r,v)
        return r
    D={'L':[h,a,b,c],'F2':[F[2][i,j] for i in range(4) for j in range(4-i)],
       'F3':[F[3][i,j] for i in range(4) for j in range(4-i)]}
    def pair(name,l,r,target):
        # D contains literal witnesses for l U + r V = M target with M a positive integer.
        x,y=l//target,r//target
        assert x*target==l and y*target==r
        eq,i,j=U(x).xgcd(U(y));assert eq==1
        m=lcm(int(i.denom()),int(j.denom()));i,j=(i*m).numer(),(j*m).numer()
        assert i*l+j*r==m*target and m>0
        D[name+'Left']=l;D[name+'Right']=r;D[name+'U']=i;D[name+'V']=j;D[name+'M']=m
        if emit:print(name,'reduced degrees',x.degree(),y.degree(),'positive integer scale bits',m.bit_length())
    for kind,pow in [('sec',2),('diag',7)]:
        e=[]
        for n in [3,2]:
            row=build(F[n],kind)
            q=row[0].gcd(row[1]).gcd(row[2]);assert q
            r=[u//q for u in row];assert all(q*x==y for x,y in zip(r,row))
            target=G**2*(c if n==3 else 1)
            scalar=q//target;assert scalar.degree()==0 and q==scalar*target
            D[kind+'R'+str(n)]=r;D[kind+'Scale'+str(n)]=int(scalar[0]);e.append(r)
        left=det(*e,ms(e[0]) if kind=='sec' else mx(e[0]))
        right=det(*e,mp(e[0]) if kind=='sec' else mx(e[1]))
        pair(kind,left,right,G**2*c**pow)
    pair('bLead',c,b,Z([1]))
    off=sum(q*(-a)**i*h**j*b**(3-i-j) for (i,j),q in F[2].items())
    pair('offLead',c,off,Z([1]))
    v=build(F[2],'two')
    vt=mt(v);z=v[0]*vt[1]-v[1]*vt[0]
    D['twoRow']=v;pair('diagLead',c,z,Z([1]))
    def serial(v):
        if isinstance(v,Z):return list(map(int,v))
        if isinstance(v,list):return list(map(serial,v))
        if isinstance(v,dict):return {k:serial(z) for k,z in v.items()}
        return v
    if emit:
        print('regular secant and diagonal exact determinants have primitive gcd g^2*c^2 and g^2*c^7 respectively')
        print('leading-zero cubic charts: exact coprimality for finite quadratic secant and finite quadratic repeated-root specialization')
        print('complete original Z[g] row and Euclid archive:',hashlib.sha256(json.dumps(serial(D),sort_keys=True,separators=(',',':')).encode()).hexdigest())
    return D
if __name__=='__main__':work()
