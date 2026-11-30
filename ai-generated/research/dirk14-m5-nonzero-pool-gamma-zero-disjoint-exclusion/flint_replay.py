"""Independent FLINT provenance for the disjoint gamma-zero arithmetic."""
from itertools import permutations,combinations
from flint import nmod_poly as P,nmod_mat as M
D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
EXPECTED={
  1237:((615,154,232),(39,202,379,847,730,481,666)),
  1361:((1320,1088,234),(976,1245,933,1173,440,728,243)),
  202751:((124749,14062,155588),(183934,124982,15585,167127,122702,4878,170011)),
  202987:((33195,143443,178625),(165858,170971,151192,87915,202630,196174,169135)),
}
for p in EXPECTED:
    dp=P(D,p);x=P([0,1],p);h=P(H,p);G=x*dp
    roots=sorted(int(-q[0]/q[1]) for q,m in dp.factor()[1] if m==1 and q.degree()==1)
    assert len(roots)==6 and dp.gcd(dp.derivative()).degree()==0
    assert all(h(r)!=0 for r in roots)
    pp=[1]*3;hp=[1]*7;n=0
    def inv(a,PP):
        q,b,_=a.xgcd(PP)
        assert q==P([1],p)
        return b
    def R(z,s,e):return [int((s*x**j).integral()(z)) for j in range(5)]+[int(e*h(z))]
    def det(q):return int(M(q,p).det())
    def moments(hull,end,Pa):
        return P([sum(int(hull[k])*pow(end,k-j,p)*pow(k-j,-1,p)
                      for k in range(j+1,hull.degree()+1))%p
                  for j in range(hull.degree())],p)%Pa
    def first(rs):return next((int(v)%p for v in rs if int(v)%p),0)
    for a,b in permutations(roots,2):
        aa=[R(a,x,0),R(a,x*x,0),R(a,x**3,1)]
        bb=[R(b,x*(x-a),0),R(b,x*x*(x-a),1)]
        v1=det(aa+[R(b,x,0),R(b,x*x,0),R(b,x**3,1)])
        v2=det(aa+bb+[[pow(b,j,p) for j in range(5)]+[0]])
        co=[(-1)**j*det([r[:j]+r[j+1:] for r in aa+bb])%p for j in range(6)]
        assert v1 and v2 and co[4]
        PP=P(co[:5],p)*pow(co[4],-1,p)
        assert PP.degree()==4 and PP.gcd(PP.derivative()).degree()==0
        assert all(PP(r)!=0 for r in roots+[0,1])
        pp=[x*y%p for x,y in zip(pp,(v1,v2,co[4]))]
        Pa=PP*x*(x-a);Pb=Pa*(x-b)
        Uh=x*(x-a)*inv(moments(Pa,a,PP),PP)%PP;Wh=inv(Uh,PP)
        f1=(x*PP).integral()*Wh%PP;f2=(x*x*PP).integral()*Wh%PP
        assert f1.degree()==2 and f1.gcd(f2).degree()==0
        K0=(G*Wh)%PP;assert K0.degree()==3
        K=K0*pow(int(K0[3]),-1,p)
        tb=moments(Pb,b,PP)*inv(x*(x-a)*(x-b),PP)*Uh%PP
        m0,m1,m2=[int((tb*x**j%PP)[3]) for j in range(3)]
        Q=P([m2+int(K[2])*m1+int(K[1])*m0,m1+int(K[2])*m0,m0],p)
        assert Q.gcd(K).degree()==0
        g0=G%PP;g1=(x*(x-a)*PP).integral()%PP
        W=(int(f1[2]),int(f1.resultant(f2)),int(K0[3]),first((m0,m1,m2)),m0*m2-m1*m1,
           int(Q.resultant(K)),first(g0[i]*g1[j]-g1[i]*g0[j] for i,j in combinations(range(4),2)))
        assert all(u%p for u in W)
        hp=[x*y%p for x,y in zip(hp,W)]
        n+=1
    assert n==30 and (tuple(pp),tuple(hp))==EXPECTED[p]
    print(f"FLINT {p}: {n} fixed pairs; clean pivots {tuple(pp)}; head-count products {tuple(hp)}.")
