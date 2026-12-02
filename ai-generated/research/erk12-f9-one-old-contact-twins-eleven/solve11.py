"""Strict IVT and nested fifth-debt solve for the actual original causal rows."""
from arbnum import Ball as Q
from fractions import Fraction
from flint import arb,fmpq
from model import mesh,roster,depth5,verify_low,solve,dot,ev,I
from itertools import combinations, product

CENTER=Fraction('0.281348182099715191271670185151101493660888418248870246631660152582567471376876055914535055674697521496184520137099578312235051817303')
EPS=Fraction(1,10**112)
Z,O=Q(0),Q(1)
def ball():
    p=Q(CENTER).v
    q=Q(EPS).v.upper()
    return Q(p+arb(0,q))
def build(t):
    v=(7574*t-921)/(22*(1844*t-21))
    u=1-4*v
    assert u>Q(Fraction(1,2))
    b=(1-u.sqrt())/2
    assert Q(Fraction(12,100))<b<Q(Fraction(13,100))
    data=roster(mesh(t,b,(0,1,2,3),Q),Q)
    assert not data['gate']
    return data,depth5(data,Q)

def enclosure(report=True):
    left=build(Q(CENTER-EPS))[1]['F']
    right=build(Q(CENTER+EPS))[1]['F']
    assert left>Q(Fraction(55,100))*Q(EPS) and right< -Q(Fraction(55,100))*Q(EPS)
    data,H=build(ball())
    assert not H['F']
    assert abs(H['det2'])>7 and abs(H['det3'])>1
    assert abs(H['a7'])>Q(Fraction(2,100)) and abs(H['a8'])>Q(Fraction(2,100))
    assert abs(H['c7']-H['c8'])>Q(Fraction(4,10))
    assert all(abs(v)>Q(Fraction(12,100000))and abs(v)<Q(Fraction(1,3))for v in data['mass'])
    assert all(abs(a-b)>Q(Fraction(9,100))for a,b in combinations(data['T'],2))
    if report:
        print('Original remaining determinant opposite at the exact rational endpoints, radius 1e-112')
        print('Outward live discriminant, all cardinal denominators, masses .00012<|w|<1/3, gaps>.09, both literal null action pivots')
        print('Left/right determinant normalized by radius:',left/Q(EPS),right/Q(EPS))
    return data,H

def finish(report=True):
    data,H=enclosure(report)
    D,D0,A7,A8,N7,N8=(H[k]for k in ('D','D0','A7','A8','N7','N8'))
    a7,a8,c7,c8=(H[k]for k in ('a7','a8','c7','c8'))
    theta=solve([[a7*(c7-c8)*u[j]for u in A7]for j in range(2)],[-u for u in D[:2]])
    assert not (D[2]+a7*(c7-c8)*dot(theta,[u[2]for u in A7]))
    z=[d+a7*dot(theta,[u[j]for u in A7])for j,d in enumerate(D0)]
    eta=solve([[a8*u[j]for u in A8]for j in range(3)],[-u for u in z])
    for k,xx,bank in ((7,theta,N7),(8,eta,N8)):
        row=data['R'][k+4]
        adj=[dot(xx,z)for z in zip(*bank,strict=True)]
        for i,a in enumerate(adj,6):
            row[i]+=a
        row[0]-=sum(adj,Z)
    verify_low(data)
    return data

def actual_words(data):
    T,Y,g,rows,rho,w=(data[k]for k in ('T','Y','g','R','rho','mass'))
    c=[Z,O,Z,O]+Y
    h=lambda x:x*(x-rho)*(2*x-rho)
    a=[l*h(1-t)for l,t in zip(w,T,strict=True)]
    R={():([O]*len(rows),[O])}
    for k in range(1,6):
        for word in product('LY',repeat=k):
            v,p=R[word[1:]]
            V,P=([dot(r,v)for r in rows],I(p)) if word[0]=='L' else ([u*y for u,y in zip(v,c,strict=True)],[Z]+p)
            R[word]=(V,P)
            assert V[:2]==V[2:4]
            if k==5:
                e=[V[4+j]-ev(P,y)for j,y in enumerate(Y)]
                assert not dot(a,e)
                assert not dot([aa*(2*(1-t)/rho-1)**2 for aa,t in zip(a,T,strict=True)],e)
    assert len(R)==63
    print('All 63 actual original reverse words; both genuine H6 debts for every length-five word enclose zero')
if __name__=='__main__':
    data=finish()
    actual_words(data)
