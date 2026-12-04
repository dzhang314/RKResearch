from pathlib import Path
import hashlib,sys
previous=Path(__file__).resolve().parents[1]/'dirk14-four-rough-spectral-center-fourteen-cuts'
assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()=='bb1f499225bbdd55989d60166b69c3ab27993cee88fc9f9c50a9ef18d066fc33'
for ln in (previous/'SHA256SUMS').read_text().splitlines():
    dg,f=ln.split();assert hashlib.sha256((previous/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(previous))
from joint8cert import *
from flint import acb_poly
import roughresformal as exact
def physical(y,z,fy,fz):
    H=2*O/3;cs=[Z,H,O,y,z];F=[O,fy,fz];A0=[[Z]*5,[H/2,H/2,Z,Z,Z]]
    D=[]
    for i,(c,f)in enumerate(zip(cs[2:],F)):
        if not i:d=[Z]
        else:
            S=M([[t**k for t in cs[2:i+3]]for k in range(1,i+2)]);nz(S.det())
            d=S.solve(M([[(c**(k+1)-f)/(k+1)]for k in range(1,i+2)])).entries()
        D.append(d);v=3*f/4;A0.append([c-v-sum(d,Z),v,*d]+[Z]*(2-i))
    def av(v):return [dot(d,v)for d in A0]
    ac2=av([c*c for c in cs]);h=[v-c**3/3 for c,v in zip(cs,ac2)];f=av(h);nz(h[1])
    check([h[i]for i in(0,2,3,4)]+[t-s/27 for t,s in zip(f[2:],F)],'1e-39')
    eta=-(y-O)**2/(10*(y-2));zet=(y*y-4*y+O)/(2*(y-2)*(2*y-O));zz=[]
    for j in (2,3,4):
        c=cs[j];Fj=F[j-2];zz.extend([av([O]*5)[j]-c,av(cs)[j]-c*c/2,av([x**3 for x in cs])[j]-(c**4/4-3*f[j]/4),av([x**4 for x in cs])[j]-(c**5/5+Fj*(-7*O/135+eta*(c-O))),av(f)[j]-f[j]*(O/3+zet*(c-O))])
    check(zz,'1e-34')
def fixed():
    g,F=center8();p=g['pc'];s=g['s']
    C=exact.A.resultant(exact.B,0);c0,fac=C.factor()
    form,= [q for q,k in fac if q.degrees()[1]==16 and k==1]
    others=exact.ps[0]*exact.ps[4]*exact.y**12*(exact.y-1)**6*(exact.y+1)**2*(exact.y-2)**4*(2*exact.y-1)**4
    assert (C==c0*others*form or C==-c0*others*form)
    nz(p[0]);nz(p[4]);pvals=[Z]*17
    for expo,cc in form.to_dict().items():
        v=A(int(cc))
        assert expo[0]==0
        for q,k in zip(p,expo[2:]):v*=q**k
        pvals[expo[1]]+=v
    nz(pvals[-1]);rr=acb_poly(pvals).roots(A('1e-72'),maxprec=1200);real=[v.real for v in rr if 0 in v.imag];print('all 16 simple ratio roots;',len(real),'real candidates, other absolute imaginary lower bound',min(abs(v.imag).lower()for v in rr if 0 not in v.imag).str(10))
    assert len(real)==6 and len(rr)==16
    for y in real:
        e=A('1e-48');m=y.mid();a=P(pvals)(m-e);b=P(pvals)(m+e);assert (a>0 and b<0)or(a<0 and b>0)
    def ep(B):return [pp(pri(mul([s,-O],B)),s),pp(pri([Z]+B),s)]
    pa,pb=ep(p)
    def L(B):
        a,b=ep(B);return [p[0]*a-B[0]*pa,pp(p,s)*b-pp(B,s)*pb]
    gate=[]
    for y in sorted(real):
        for xq in (Z,O,-O,2*O,O/2):nz(y-xq)
        l=nz(y*y-4*y+O);z=-y*(y+O)/l;vf=y**3*(y-2)/(O-2*y);wf=y**3*(y-2)*(y+O)**2*(5*y*y-14*y+5)/l**4
        f1=P([q*(y**j-vf)for j,q in enumerate(p)]);f2=P([q*(z**j-wf)for j,q in enumerate(p)])
        nz(f1[4]);nz(f2[4]);n1=f1;n2=f2
        while n2.degree()>1:
            nz(n2[n2.degree()]);nr=n1%n2;assert nr.degree()==n2.degree()-1,(nr,n2);n1,n2=n2,nr
        nz(n2[1]);x=-n2[0]/n2[1];check([f1(x),f2(x)],'1e-40');[nz(x*q)for q in (O,y,z)];xx=[x,x*y,x*z];B=hull(xx);h=L(B);v=L([Z]+B);det=h[0]*v[1]-h[1]*v[0];nz(det);gate.append(det);[nz(P(p)(t0))for t0 in xx];physical(y,z,vf,wf)
        print('three rough clocks',*[t.str(10)for t in xx],'fourth measured resultant',det.str(8))
    print('all first-three rough branches fail the first measured row after four at this center; min absolute veto',min(abs(t).lower()for t in gate).str(8))
if __name__=='__main__':
    from classification import verify
    verify();fixed()
