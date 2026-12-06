"""Two primitive determinants in the quadratic field and a separate fixed-clock rank test."""
from sympy import QQ,sqrt
from sympy.polys.rings import ring
from functools import lru_cache
from itertools import combinations,product
K0=QQ.algebraic_field(sqrt(15));R,T=ring('T',K0);one=T*0+1
sf=lambda v:R.ground_new(K0.from_sympy(v))
S15=sf(sqrt(15));rate=[(5*one-S15)/10,one/2,(5*one+S15)/10];ww=[5,8,5]
B=lambda z:z*z*(z-2)**2/4
P=lambda z:z*z*(z-2)/4
K=lambda z:-z*z*(6*z*z-23*z+21)/12
J=lambda z:z**3*(3*z*z-15*z+20)/48
D=lambda z:-(z-2)*(z+7)/4
IB=lambda z:z**3/3-z**4/4+z**5/20
IZB=lambda z:z**4/4-z**5/5+z**6/24
IK=lambda z:-7*z**3/12+23*z**4/48-z**5/10
def calc(last,h,early,first=-1):
 if first<0:
  aa,bb=(j for j in range(3)if j!=last)
  zs=[one,2*one,rate[aa]*T,rate[bb]*T,rate[last]*T]
  weights=[0,0,ww[aa],ww[bb]]
 else:
  aa=3-first-last
  zs=[one,2*one,T,rate[aa]/rate[first],rate[last]/rate[first]]
  weights=[ww[first],0,0,ww[aa]]
 C=ww[last]
 mean=lambda vs:sum(w*x for w,x in zip(weights,vs))
 _,_,a,b,c=zs;ss=lambda z:(z-h)*B(z)
 gs=[ss(z)for z in zs];gs[-1]=-mean(gs)/C;gc=gs[-1]
 fac=(c-h)*(c-2)
 u=mean([B(z)for z in zs])*fac+C*(c-2)*gc
 n=(mean([K(z)for z in zs])+C*J(c))*fac+C*D(c)*gc
 if early:den=one;num=-(h+7)*one/4
 else:den=u;num=n
 ps=[den*K(z)-num*B(z)for z in zs];delta=-mean(ps)/C-ps[-1];ps[-1]+=delta
 Q=c*(c-1)*(c-2)*(c-a)*(c-b);Is=[];It=[]
 for z in zs:
  V=lambda j:z**(j+4)/(j+4)-3*z**(j+3)/(j+3)+2*z**(j+2)/(j+2)
  IN=V(2)-(a+b)*V(1)+a*b*V(0)
  Is.append(Q*(IZB(z)-h*IB(z))+(gc-ss(c))*IN)
  It.append(Q*(den*IK(z)-num*IB(z))+delta*IN)
 cols=[gs,[z*g for z,g in zip(zs,gs)],ps,[z*g for z,g in zip(zs,ps)],Is,It]
 def det(ids):
  @lru_cache(None)
  def de(i,js):
   if not js:return one
   return sum((-1)**k*cols[j][i]*de(i+1,js[:k]+js[k+1:])for k,j in enumerate(js))
  return de(0,ids)
 e,f=[det((0,1,2,3,j))for j in (4,5)]
 gd=e.gcd(f); degs=e.degree(),f.degree(),gd.degree()
 guard=[T,T-2,*[x-y for x,y in combinations(zs,2)],den]
 for gu in guard:
  while (G:=gd.gcd(gu)).degree()>0:gd=gd.exquo(G)
 valid=u.gcd(n)
 for gu in guard[:-1]:
  while (G:=valid.gcd(gu)).degree()>0:valid=valid.exquo(G)
 return degs,gd.degree(),valid.degree()
def variable_cases():
    total=0
    for first in (-1,0,2):
        for last,h,early in product(range(3),(0,1),(False,True)):
            if last==first:continue
            degrees,common,singular=calc(last,h,early,first)
            assert min(degrees)>0 and common==singular==0
            total+=1
    assert total==28
    print('28 characteristic-zero profiles: both primitive determinants have no common allowed root over Q(sqrt(15)), including denominator strata.')
def fixed_cases():
    from pathlib import Path
    import runpy
    from flint import nmod_poly,nmod_mat
    from itertools import combinations,permutations
    d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/check.py'))
    s,p,q,Z,solve,P,B,K,J,D0=(d[k] for k in ('s','p','q','Z','solve','P','B','K','J','D0'))
    def aligned_pair(ss,h,a,b,E,A,T):
        val=lambda S,z:int(S(z))
        ka=q(val(K,1),val(B,1))
        vb=q(-A*(a-1)*val(B,a)-E*(h-1)*val(B,h),T*(b-1)*(b-2))
        chi=(ka*(b-2)*vb-q(E*(val(K,h)-ka*val(B,h))+A*(val(K,a)-ka*val(B,a)),T))%p
        C=q(4*(chi-val(J,b)-val(D0,b)*vb),5)
        assert C and len(set([0,1,2,h,a,b]))==6
        f=ss*Z*(132*(ss*Z)**5-330*(ss*Z)**4+300*(ss*Z)**3-120*(ss*Z)**2+20*(ss*Z)-1)
        sites=[1,2,h,a,b];us=[val(B,z) for z in sites[:-1]]+[(b-2)*vb%p]
        cs=[val(K,z) for z in sites[:-1]]+[chi]
        matrix=[[u,u*z,u*z*z,k,k*z] for z,u,k in zip(sites,us,cs)]
        last=solve(matrix,[0,0,0,0,1]);rows=[]
        for S,change in [(f,0),(K.integral(),-C*(Z+7)*q(1,4)),((Z*B).integral(),C*Z)]:
            coef=[x+y*change for x,y in zip(solve(matrix,[val(S,z)for z in sites]),last)]
            Q=coef[0]+Z*coef[1]+Z**2*coef[2];D=coef[3]+Z*coef[4]
            rows.append(((Z-2)*Q+D0*D,S-J*D))
        L,R=rows[0];div=Z*(Z-1)*(Z-2)**2*(Z-a)*(Z-h)
        fs=[]
        for l,r in rows[1:]:
            det=L*r-l*R
            f,rem=divmod(det,div)
            assert not rem and f.degree()==4
            fs.append(f)
        assert fs[0].gcd(fs[1]).is_one()
    def joint(scale,h,a,b,E,A,T):
        ev=lambda f,x:int(f(x))
        y=scale*Z;F=y*(132*y**5-330*y**4+300*y**3-120*y**2+20*y-1)
        z0,w,l=h,a,b
        known=[1,2,h,a,b];den=Z*(Z-1)*(Z-2)*(Z-z0)
        assert len(set([0,*known]))==6
        # Multiplier for v_b in terms of u_a=(a-2)v_a, from the first donor mean.
        polys=[B,Z*B,Z**2*B,K,Z*K,K.integral(),(Z*B).integral(),F]
        def coefficients(k):
            ua=(a-2)*k%p;ca=(ev(J,a)+ev(D0,a)*k)%p
            uh=ev(B,h);ch=ev(K,h);slope=q(ev(K,1),ev(B,1))
            vb=q(-A*(a-1)*ua-E*(h-1)*uh,T*(b-1)*(b-2));ub=(b-2)*vb%p
            cb=(slope*ub-q(E*(ch-slope*uh)+A*(ca-slope*ua),T))%p
            us=[ev(B,1),ev(B,2),uh,ua,ub];cs=[ev(K,1),ev(K,2),ch,ca,cb]
            li=known.index(l);c=q(4*(cs[li]-ev(J,l)-ev(D0,l)*q(us[li],l-2)),5)
            matrix=[]
            for z,u,v in zip(known,us,cs):
                row=[u,z*u,z*z*u,v,z*v,ev(polys[5],z),ev(polys[6],z),ev(F,z)]
                if z==l:row[5]-=q((w+7)*c,4);row[6]+=w*c
                matrix.append(row)
            out=[]
            for idx,ids in enumerate([(0,1,2,3,4,7),*combinations(range(7),6)]):
                rows=[[r[j]for j in ids]for r in matrix]
                cof=[(-1)**(i+5)*int(nmod_mat([r[:i]+r[i+1:]for r in rows],p).det()) for i in range(6)]
                pol=sum(c*polys[j]for c,j in zip(cof,ids))
                reduced,rem=divmod(pol,den*(Z if idx else 1))
                assert not rem and reduced.degree()<=(1 if idx else 2)
                out.append([int(reduced[j])for j in range(3)])
            return out
        deg=2
        grid=list(range(1,deg+2));vs=[coefficients(t)for t in grid];vand=[[t**i for i in range(deg+1)]for t in grid]
        coeff=[[nmod_poly(solve(vand,[v[i][j]for v in vs]),p)for j in range(3)]for i in range(8)]
        assert [[ev(c,7)for c in row]for row in coeff]==coefficients(7)
        c0,c1,c2=coeff[0];lines=[row[:2]for row in coeff[1:]]
        es=[a*d-c*b for (a,b),(c,d) in combinations(lines,2)]
        es.extend(c0*b**2-c1*a*b+c2*a**2 for a,b in lines)
        factor=Z-ev(P,w)
        fs=[]
        for i,v in enumerate(es):
            f,rem=divmod(v,factor)
            assert not rem and f.degree()==(2 if i<21 else 3)*deg-factor.degree()
            fs.append(f)
        g=fs[0]
        for f in fs[1:]:g=g.gcd(f)
        assert g.is_one()
    rd=lambda z:int(s['red'](z)[0]);weights=[5,8,5];n=0
    for t in s['roots']:
        G=list(map(rd,s['gauss'](t)))
        for H in s['fixed'][1:]:
            if H==s['half']:continue
            scale=rd(H)
            assert 2*scale%p not in list(map(rd,s['fixed']))+G
            for i,j,k in permutations(range(3)):
                args=scale,q(G[i],scale),q(G[j],scale),q(G[k],scale),weights[i],weights[j],weights[k]
                aligned_pair(*args);joint(*args);n+=1
    assert n==150
    print('Fixed first clock: all 150 two-initial-Gaussian and 150 one-initial-Gaussian assignments give full-degree coprime residuals.')
if __name__=='__main__':variable_cases();fixed_cases()
