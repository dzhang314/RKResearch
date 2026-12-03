"""Rebuild both real/characteristic-zero donor gates by ordinary polynomial integration."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re
from flint import fmpq_poly as Q
def digest(p):
    return hashlib.sha256(str([str(v) for v in p]).encode()).hexdigest()[:16]
def phase(repo,d):
    ai=repo/'ai-generated'
    factors=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
    p=Q(factors['d'+str(d)]);src=(ai/('lean/RKCert/ReviewedNative/SDIRK8DelayedPhaseData%d.lean'%d)).read_text()
    def source(k):
        db=lambda s:re.search('^def '+k+s+r' : \w+:=(.*)$',src,re.M).group(1)
        return (Q(ast.literal_eval(db('N')))/int(db('D')))%p
    def qi(a):
        z,u,_=a.xgcd(p);assert z==1;return u%p
    if d==7:
        k=source('shift7');u=source('product7');S=1+k;P=k-u
    else:S=P=Q(0)
    class E:
        def __init__(self,a=0,b=0):
            if isinstance(a,E):self.a,self.b=a.a,a.b;return
            self.a,self.b=Q(a)%p,Q(b)%p
        def __add__(self,v):
            v=E(v);return E(self.a+v.a,self.b+v.b)
        __radd__=__add__
        def __neg__(self):return E(-self.a,-self.b)
        def __sub__(self,v):return self+-E(v)
        def __rsub__(self,v):return E(v)+-self
        def __mul__(self,v):
            v=E(v);z=self.b*v.b;return E(self.a*v.a-P*z,self.a*v.b+self.b*v.a+S*z)
        __rmul__=__mul__
        def __pow__(self,n):
            if n==0:return E(1)
            if n<0:return self.inv()**-n
            u=self**(n//2);return (u*u)*self if n%2 else u*u
        def __eq__(self,v):
            v=E(v);return self.a==v.a and self.b==v.b
        def inv(self):
            ac=self.a+S*self.b;u=qi((self.a*ac+P*self.b*self.b)%p);return E(ac*u,-self.b*u)
        def __truediv__(self,v):return self*E(v).inv()
        def print(self):return (digest(self.a),digest(self.b))
    g=E(Q([0,1]));x=E(0,1) if d==7 else E(source('clock28'));y=x-E(k) if d==7 else 1-x
    return E,g,x,y
def bank(E,g,x,y,rev):
    # The scalar column starts at the constant one. N means integration
    # from 0 minus g times identity; the printed clock c(t) is exactly t.
    def read(w):
        q=[E(1)]
        for l in w:
            r=[E() for _ in range(1+len(q))]
            for j,a in enumerate(q):
                if l is None:r[j]-=g*a;r[j+1]+=a/(j+1)
                else:r[j]-=l*a;r[j+1]+=a
            q=r
        return 40320*sum((v/(i+1) for i,v in enumerate(q)),E())
    hop=[None];s=hop*3;t=hop*4;f=hop*2+[x];r=[y]+hop*2
    def F(w):return read(t+s)*read(w+r)-read(t+r)*read(w+s)
    def R(w):return read(s+t)*read(f+w)-read(f+t)*read(s+w)
    if rev:
        m=[(-1)**j*R([1-g]*j) for j in range(5)];u=R(hop*2);v=-R([1-g]+hop*2);X=1-g-y
    else:
        m=[F([g]*j) for j in range(5)];u=F(hop*2);v=F(hop*2+[g]);X=x-g
    Z=3*X/2;L=X-Z;A=v-Z*u;B=X*u-v
    k=lambda h:g*g+2*g*h-h*h
    def raw(t):
        P=lambda h:h*h-2*g*h+t-g*g
        D=lambda h,j:h*P(h)*(h-j)
        M=lambda j:m[4]-(2*g+j)*m[3]+(2*g*j+t-g*g)*m[2]-(t-g*g)*j*m[1]
        S=m[4]-4*g*m[3]+2*g*g*m[2]+4*g**3*m[1]+g**4*m[0]
        return (L*L*S+4*L*(k(X)*A+k(Z)*B))*M(Z)*M(X)+4*A*A*D(X,Z)*M(X)+4*B*B*D(Z,X)*M(Z)
    q0=raw(E(0));q1=(raw(E(1))-raw(E(-1)))/2;q2=(raw(E(1))+raw(E(-1)))/2-q0
    assert q0==0 and all(q*q.inv()==1 for q in (g,X,Z,L,A,B,q1,q2))
    t=-q1/q2
    for s0 in [t,E(2),g,x,y]:assert raw(s0)==q0+q1*s0+q2*s0*s0
    return t
def main():
    a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);q=a.parse_args();repo=q.repo.resolve()
    f=repo/'ai-generated/research/sdirk-eight-depth-seven-detected-double-ends-impossible/quadratics.py'
    spec=importlib.util.spec_from_file_location('oldq',f);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    for d in (7,28):
        E,g,x,y=phase(repo,d)
        previous=old.run(d)
        for rev,oldq in zip([False,True],previous[-2:]):
            t=bank(E,g,x,y,rev);b=oldq[0];oldbeta=E((b+[0])[0],(b+[0,0])[1])
            assert t==g*g*oldbeta
            print('d%d'%d, 'signed' if rev else 'ordinary','two live coefficients, zero constant; nonzero root B/g^2 agrees on whole original clock algebra',*oldbeta.print())
if __name__=='__main__':main()
