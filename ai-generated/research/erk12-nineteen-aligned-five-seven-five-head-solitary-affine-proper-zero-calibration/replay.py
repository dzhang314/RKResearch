"""Exact source-field constructions and unit-degree mod-59 checks."""
import sys, json
from pathlib import Path

if len(sys.argv)<2 or sys.argv[1] not in ('mid','quartic'):
    raise SystemExit('usage: replay.py {mid|quartic} [--json]')
sys.dont_write_bytecode=True
prior=Path(__file__).resolve().parents[1]/'erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-deficient-eight-donor'
sys.path.insert(0,str(prior))
from exact_poly import PP as B

def quo(a,z):
    q=[a[-1]]
    for c in reversed(a[1:-1]):q.append(c+z*q[-1])
    assert not (a[0]+z*q[-1])
    return q[::-1]
def ev(a,x):
    y=0
    for z in a[::-1]:y=y*x+z
    return y
def mul(F,G):
    Z=[0]*(len(F)+len(G)-1)
    for i,a in enumerate(F):
        for j,b in enumerate(G):Z[i+j]=Z[i+j]+a*b
    return Z
def add(F,G,sgn=1):
    Z=[0]*max(len(F),len(G))
    for i,a in enumerate(F):Z[i]=Z[i]+a
    for j,b in enumerate(G):Z[j]=Z[j]+sgn*b
    return Z
def hom(f,a,b):return sum(e*a**i*b**(len(f)-1-i) for i,e in enumerate(f))
def det(A):
    if len(A)==1:return A[0][0]
    v=0
    for j,a in enumerate(A[0]):
        if a:v=v+(-1)**j*a*det([r[:j]+r[j+1:] for r in A[1:]])
    return v

def body(t,H):
    one=t**0; zero=0*one
    p=2*t; U=t**3
    Hp,Ht=ev(H,p),ev(H,t)
    W=[20*t*t,-15*t,3*one]
    S=1000*t**4+360*H[3]*t**3+120*H[2]*t*t+36*H[1]*t+9*H[0]
    T=2400*t**4+800*H[3]*t**3+240*H[2]*t*t+60*H[1]*t+9*H[0]
    k=t*T
    Cp=Hp+t*ev([i*a for i,a in enumerate(H) if i],p)
    R=[t*Hp-p*Cp,Cp]
    q=quo(quo(add([4*t**4*a for a in H],mul(mul(R,[zero,one]),W),-1),p),p)
    DD4=add([t**4*(Hp-Cp)*a for a in H],[Ht*a for a in mul(R,[0,0,p,-one])],-1)
    DD3=quo(DD4,t)
    vs=[sum(DD3[i+j+1]*k**j*S**(2-j) for j in range(3-i)) for i in range(3)]
    D3=mul([-t,one],vs)
    eq=hom(DD3,k,S)
    def rem(F,G):
       Z=list(F)+[0]*max(0,len(G)-1-len(F)); e=len(G)-1
       for i in range(len(Z)-1,e-1,-1):
          b=Z[i]/3
          for j,g in enumerate(G[:e]):Z[i-e+j]=Z[i-e+j]-b*g
       return Z[:e]
    prim=[0]+[a/(j+1) for j,a in enumerate(mul([0,-p,one],D3))]
    qt=mul([p*p,-2*p,one],q)
    om=det([rem(a,[0]+W) for a in [qt,[0]+qt,mul(prim[2:],[-k,S])]])
    return eq, om

def main():
    t,xi=B.gen(),B.xi()
    H=quo([B(a)/132 for a in [-1,20,-120,300,-330,132]],xi)
    f,g=body(t,H)
    assert [f.degree(),g.degree()]==[23,39]
    uf,ug=f//t**3,g//t**11
    assert uf*t**3==f and ug*t**11==g
    assert [uf.degree(),ug.degree()]==[20,28]
    ell=59
    x=30 if sys.argv[1]=='mid' else 29
    if x==30:
        assert (2*x-1)%ell==0
    else:
        assert (66*x**4-132*x**3+84*x**2-18*x+1)%ell==0
    f,g=[a.mod_at(ell,x) for a in (uf,ug)]
    assert [f.degree(),g.degree()]==[20,28]
    one,u,v=f.xgcd(g)
    assert one==1 and u*f+v*g==1
    data=[[int(z[i]) for i in range(d)] for z,d in zip((f,g,u,v),(21,29,28,20))]
    data += [pow(data[0][-1],-1,ell),pow(data[1][-1],-1,ell)]
    print(f'{sys.argv[1]} ξ={x}: degrees 23/39 then 20/28, mod 59 leaders {data[0][-1]}/{data[1][-1]}, Bézout verified',file=sys.stderr)
    if '--json' in sys.argv:
        print(json.dumps([x,[data]],separators=(',',':')))

if __name__=='__main__':
    main()
