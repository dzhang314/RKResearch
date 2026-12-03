"""Rebuild the four literal equations, then use independent double elimination over Z."""
import argparse,ast,hashlib,re
from functools import cache
from pathlib import Path
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z,fmpq_poly as A,fmpq as QQ
from sympy import expand,Poly,Rational,symbols

ap=argparse.ArgumentParser();ap.add_argument('--sources',type=Path);args=ap.parse_args()
S=args.sources or Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
g,x,y=symbols('g x y');ax,ay=g*x,g*y

@cache
def nextword(w,n):
    if w=='':return Rational(1,n)
    l=w[0];after=w[1:];up=nextword(after,n+1)
    if l=='N':v=up/n-g*nextword(after,n)
    else:v=up-(g+ax if l=='X' else 1-g-ay)*nextword(after,n)
    return expand(v)
def ab(t):return g*g*(3*t-2*g),4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
a,e=ab(ax);b,f=ab(ay)
def model(w):
    return sum(l*r*nextword(i+w+j,1) for l,i in ((a,'NX'),(-e,'NN'))
               for r,j in ((-b,'YN'),(-f,'NN')))
def top(E,vars):
    q=Poly(expand(E),*vars,domain='ZZ');return {i:int(v) for i,v in q.as_dict().items()}
def native(name):
    return (S/(name+'.lean')).read_text()
def arrays(file,n):
    t=re.search(r'^def '+n+r' : ℕ→ZP\n((?:  \| \d+ => \[[^\n]*\]\n)+)',native(file),re.M)[1]
    return [Z(ast.literal_eval(x)) for x in re.findall(r'=> (\[[^\n]*\])',t)]
def rows(name):
    t=native('SDIRK8CentralSecant'+name.title()+'Data')
    return [Z(ast.literal_eval(q)) for q in re.findall(r'^def '+name+r'\d : ZP := (\[[^\n]*\])$',t,re.M)]
def liftUni(d):
    assert all(j==k==0 for i,j,k in d)
    return Z([d.get((i,0,0),0) for i in range(max(a for a,_,_ in d)+1)])
C=MC.get(('g','x','y'));X=Z([0,1]);Zx=A([0,1]);ij=[(i,j) for i in range(4) for j in range(4-i)]
fn=arrays('SDIRK8LostOriginalPolys','L')
base=sum(sum(int(z)*g**i for i,z in enumerate(v))*x**j for j,v in enumerate(fn))
original=40320*(a*nextword('NXNNNNN',1)-e*nextword('NNNNNNN',1))/g**3
assert top(base,(g,x))==top(original,(g,x))
H=C.from_dict(top(original,(g,x,y)));V=C.from_dict({(i,k,j):z for (i,j,k),z in H.to_dict().items()})
out=[]
for k in [3,2]:
    q=top(40320*model('N'*k)/g**6,(g,x,y));p=C.from_dict(q)
    u=arrays('SDIRK8CentralSecantModel'+str(k),'f'+str(k))
    value=sum(sum(int(z)*g**d for d,z in enumerate(v))*(x+y)**i*(x*y)**j for (i,j),v in zip(ij,u))
    assert top(value,(g,x,y))==q
    # This second route never identifies the two variables or inverts the cubic lead.
    i1=p.resultant(V,2)
    end=liftUni(H.resultant(i1,1).to_dict())
    prim=end//end.content()
    if prim.leading_coefficient()<0:prim=-prim
    assert (i1.degrees()[0],i1.degrees()[1],end.degree())==({3:(34,6,138),2:(31,9,150)}[k])
    out.append(prim)
    print('literal',k,'nested full resultants: inner (g,x)',tuple(map(int,i1.degrees()[:2])),'outer degree',prim.degree(),
          'primitive SHA256',hashlib.sha256((';'.join(map(str,prim))+';').encode()).hexdigest())
    # Independent evaluation of the two regular affine rows: in the
    # distinct-root case use the third root z and Vieta, never the
    # multiplication operators of the certificate generator.
    for z in [-8,-3,-1,1,2,4,13]:
        h,a0,b0,c=map(lambda t:t(z),fn);assert c and z
        L=A([h,a0,b0,c])
        for kind in ['sec','on']:
            s,p=(-QQ(b0,c)-Zx,Zx**2+QQ(b0,c)*Zx+QQ(a0,c)) if kind=='sec' else (2*Zx,Zx**2)
            vs=sum((wi(z)*s**i*p**j for (i,j),wi in zip(ij,u)),A([]))
            row=rows(kind+('Three' if k==3 else 'Two'));u0,u1,u2=[w(z) for w in row]
            linear=u0+u1*(s if kind=='sec' else Zx)+u2*(p if kind=='sec' else Zx**2)
            mult=(-8*z*z*c if k==3 else 16*z*z)
            assert ((c**(2 if kind=='sec' else 4))*vs-mult*linear)%L==0
assert out[0].gcd(out[1])==X**24
print('whole original primitive gcd of the two independently nested resultants is exactly g^24; no specialized physical value')
print('original normalized L and both literal symmetric native forms checked coefficientwise; distinct-third-root and diagonal quotient controls in all 28 signed rational charts')
