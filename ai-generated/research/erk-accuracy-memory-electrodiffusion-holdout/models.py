#!/usr/bin/env python3
"""Five frozen benign application formulations; exact rational polynomial RHS.

The direct physical functions below are also used by the independent binary64
ODE solver, rather than evaluating the generated monomial table.  Parameters
are illustrative dimensionless choices, not fitted application data.
"""
import json,math
from pathlib import Path
import sympy as S
BASE=Path(__file__).resolve().parent


def poisson_matrix(n):
    L=S.zeros(n)
    for i in range(n):
        L[i,i]=2;L[i,(i-1)%n]=-1;L[i,(i+1)%n]=-1
    J=S.ones(n)/n
    K=(L+J).inv()-J
    assert L*K==S.eye(n)-J and K*S.ones(n,1)==S.zeros(n,1)
    return K

K6=poisson_matrix(6)


def physical(key,t,y,R):
    # R(a,b) produces a commensurate exact rational or float constant.
    if key=='gle-exponential-memory':
        q,p,z0,z1,z2=y
        return [p,q-q**3+z0+z1/2+z2/4,-p-z0,-p/2-4*z1,-p/4-16*z2]
    if key=='bouc-wen-positive-branch':
        q,p,z=y
        return [p,R(3,2)+t/2-2*q/3-4*z/3-p/4,p*(1-3*z*z/4)]
    if key=='moving-mesh-equidistribution':
        x=[R(0,1),*y,R(1,1)];chi=R(1,3)+t/8
        flux=[]
        for a,b in zip(x,x[1:]):
            mid=(a+b)/2;M=1+8*(mid-chi)**2
            flux.append(M*(b-a))
        return [b-a for a,b in zip(flux,flux[1:])]
    if key=='periodic-ionic-electrodiffusion':
        n=6;p=y[:n];m=y[n:];q=[a-b for a,b in zip(p,m)]
        phi=[sum(R(int(K6[i,j].p),int(K6[i,j].q))*q[j]for j in range(n))for i in range(n)]
        out=[]
        for c,sign in ((p,1),(m,-1)):
            f=[]
            for i in range(n):
                j=(i+1)%n
                f.append(c[j]-c[i]+sign*(c[i]+c[j])*(phi[j]-phi[i])/2)
            out.extend(f[i]-f[(i-1)%n]for i in range(n))
        return out
    if key=='nonlocal-aggregation-gradient':
        masses=[R(1,8),R(3,8),R(1,4),R(1,4)]
        z=[(y[2*i],y[2*i+1])for i in range(4)]
        out=[]
        for a,b in z:
            dx=dy=R(0,1)
            for (c,d),m in zip(z,masses):
                u=a-c;v=b-d;g=m*(u*u+v*v-1)
                dx-=g*u;dy-=g*v
            out.extend([dx,dy])
        return out
    raise KeyError(key)


def Qs(s):return [str(S.Rational(a))for a in s.split()]

def guards_pos(ids):return [{"label":f"state {i} positive","const":"0","terms":[[i,"1"]]}for i in ids]

def guards_mesh(n):
    g=[{"label":"first mesh point >0","const":"0","terms":[[0,"1"]]}]
    g += [{"label":f"mesh gap {i+1} positive","const":"0","terms":[[i,"-1"],[i+1,"1"]]}for i in range(n-1)]
    g += [{"label":"last mesh point <1","const":"1","terms":[[n-1,"-1"]]}]
    return g

def model_specs():
    yield dict(id='gle-exponential-memory',domain='statistical mechanics',subtype='finite exponential memory in nonlinear potential',
      source=['https://doi.org/10.1088/0951-7715/24/5/013','https://arxiv.org/abs/1003.4203'],
      why='Deterministic drift of the quasi-Markovian generalized Langevin representation with three relaxation modes; nonlinear double-well force plus causal memory. We omit the stochastic forcing, and do not claim this deterministic solution is the mean of the SDE.',
      mathematical='q\'=p, p\'=q−q³+∑λ_j z_j, z_j\'=−λ_j p−a_j z_j, λ=(1,1/2,1/4), a=(1,4,16). Distinct from local viscous damping, thermostat feedback and FENE tensor relaxation.',
      variables=['q','p','z0','z1','z2'],states=[Qs(s)for s in ['1/8 1/2 1/4 -1/8 1/16','5/4 -1/4 1/8 0 -1/16','-3/4 3/8 -1/2 1/4 -1/8']],
      regimes=['near saddle with memory preload','outside positive well with reversed momentum','negative well and mixed memory'],h='1/32',guards=[],tags=['autonomous','polynomial3','memory','multiscale','dissipative'])
    yield dict(id='bouc-wen-positive-branch',domain='structural mechanics',subtype='hysteretic restoring force on smooth branch',
      source=['https://doi.org/10.1061/JMCEA3.0002106','https://doi.org/10.1061/(ASCE)0733-9399(2006)132:6(610)'],
      why='Bouc–Wen first-order hysteretic internal variable coupled to a second-order oscillator. We test only the smooth v>0,z>0 branch (n=2), with every reference tube and RK stage checked for branch validity; not an event/hysteresis reversal solver.',
      mathematical='q\'=v, v\'=3/2+t/2−(2/3)q−(4/3)z−v/4, z\'=v(1−3z²/4). The last equation is the v,z positive branch of A v−β|v||z|z−γv|z|² with A=1,β+γ=3/4.',
      variables=['q','v','z'],states=[Qs(s)for s in ['1/4 1/2 1/4','-1/2 3/4 1/2','1/8 1 5/8']],
      regimes=['loading from moderate displacement','positive-rate recovery from negative displacement','higher initial hysteretic displacement'],h='1/32',guards=guards_pos([1,2]),tags=['nonautonomous','polynomial3','hysteretic-memory','smooth-branch'])
    yield dict(id='moving-mesh-equidistribution',domain='computational mathematics',subtype='moving mesh PDE equidistribution dynamics',
      source=['https://doi.org/10.1137/0731038','https://doi.org/10.1137/S0036142993256441'],
      why='MMPDE5 dynamics for mesh coordinates, not physical state diffusion. Fixed endpoints with a moving positive monitor, finite flux discretization; preserve strict mesh ordering. Normalize the computational-space/time factor into time.',
      mathematical='x_t=(M x_ξ)_ξ/τ. Five interior vertices; fixed endpoints 0,1. Face flux M((x_i+x_{i+1})/2,t)(x_{i+1}−x_i), M=1+8(x−1/3−t/8)²; use adjacent flux difference. The factor 1/(τΔξ²) is absorbed into time.',
      variables=[f'x{i+1}'for i in range(5)],states=[Qs(s)for s in ['1/10 1/4 1/2 3/4 9/10','1/16 1/8 3/8 5/8 7/8','1/5 2/5 9/20 4/5 19/20']],
      regimes=['moderately symmetric mesh','clustered left vertices','small interior gap'],h='1/32',guards=guards_mesh(5),tags=['nonautonomous','polynomial3','moving-coordinate','dissipative','ordered-mesh'])
    yield dict(id='periodic-ionic-electrodiffusion',domain='electrochemistry and continuum transport',subtype='nonlocal Poisson–Nernst–Planck drift diffusion',
      source=['https://www.sciencedirect.com/science/article/pii/S0021999114001624','https://www.sciencedirect.com/science/article/pii/S0377042724000335'],
      why='Two dimensionless charged species in a generic periodic electrolyte; self-consistent potential is eliminated exactly by the mean-zero discrete Poisson inverse. Dissipative flux transport differs from collisionless gravitational Vlasov–Poisson and local diffusion. No biological application or device-parameter optimization.',
      mathematical='p_t=Δp+∇·(p∇φ), n_t=Δn−∇·(n∇φ), −Δφ=p−n. Six unit-spaced periodic cells; centered face concentration, exact rational inverse of −Δ on mean-zero vectors; species face differences telescope. Off-neutral roundoff states use the same mean-zero projection (documented extension).',
      variables=[f'p{i}'for i in range(6)]+[f'n{i}'for i in range(6)],states=[Qs(s)for s in ['1 5/4 3/4 9/8 7/8 1 7/8 1 9/8 3/4 5/4 1','1/4 3/2 5/4 3/4 1 5/4 3/2 1/2 1 1/4 5/4 3/2','9/8 7/8 5/4 3/4 1 1 5/4 3/4 7/8 9/8 1 1']],
      regimes=['small ionic concentration contrast','near-depletion contrast with equal total masses','opposed asymmetric charge pattern'],h='1/32',guards=guards_pos(range(12)),tags=['autonomous','polynomial2','nonlocal','conservative','dissipative','positive-density'])
    yield dict(id='nonlocal-aggregation-gradient',domain='soft matter and computational mathematics',subtype='pair-potential particle gradient flow',
      source=['https://arxiv.org/abs/1507.07405','https://doi.org/10.1007/s00211-018-0958-2'],
      why='Finite point approximation of a first-order aggregation gradient flow with a smooth attraction–repulsion interaction potential. Unlike point vortices, the vector field is a gradient and the weighted center is conserved; unlike a mechanical elastic lattice, positions evolve by overdamped all-to-all coupling.',
      mathematical='Four planar positions q_i, masses (1/8,3/8,1/4,1/4), pair potential W(r)=|r|⁴/4−|r|²/2, q_i\'=−∑m_j∇W(q_i−q_j). Smooth illustrative potential in the general aggregation equation; no singular collapse or continuum-convergence assertion.',
      variables=[f'q{i}{a}'for i in range(4)for a in 'xy'],states=[Qs(s)for s in ['-3/8 -1/4 1/2 -1/8 1/4 5/8 -1/2 1/4','-5/8 0 -1/8 1/16 1/4 -1/16 5/8 0','-1/4 1/8 -3/16 1/16 1/8 3/16 1/16 -1/8']],
      regimes=['irregular quadrilateral','near-collinear distribution','compact cluster'],h='1/32',guards=[],tags=['autonomous','polynomial3','nonlocal','gradient-flow','dissipative'])


def generate():
    out=[];checks=[]
    for m in model_specs():
        x=list(S.symbols(m['variables']));d=len(x);t=S.Symbol('t');allx=(*x,t)
        f=physical(m['id'],t,x,S.Rational)
        polys=[S.Poly(v,*allx,domain=S.QQ)for v in f]
        rows=[]
        for p in polys:
            row=[]
            for powers,coef in p.terms():
                mon=[i for i,n in enumerate(powers)for _ in range(n)]
                if coef:row.append([str(coef),mon])
            rows.append(sorted(row,key=lambda r:(len(r[1]),r[1])))
        m['dimension']=d;m['degree']=max(p.total_degree()for p in polys);m['monomials']=rows
        m['equations']=[str(p.as_expr())for p in polys];m['aux']=[];m['duplicate_group']=m['id'];m['broad_domain']=m['domain']
        assert m['degree']<=3
        rec={'id':m['id'],'dimension':d,'degree':m['degree'],'monomials':sum(map(len,rows)),'exactPhysicalReplay':0}
        for i,r in enumerate(m['states']):
            assert len(r)==d;z=list(map(S.Rational,r));tt=S.Rational(i,16);v=physical(m['id'],tt,z,S.Rational)
            w=[sum(S.Rational(c)*math.prod((z+[tt])[j]for j in mon)for c,mon in a)for a in rows]
            assert v==w,(m['id'],i);rec['exactPhysicalReplay']+=d
        if m['id']=='gle-exponential-memory':
            q,p,*z=x;energy=(q*q-1)**2/4+p*p/2+sum(a*a/2 for a in z)
            assert S.expand(sum(S.diff(energy,y)*a for y,a in zip(x,f))+sum(a*b*b for a,b in zip([1,4,16],z)))==0
            rec['energyDissipationIdentity']=True
        if m['id']=='periodic-ionic-electrodiffusion':
            assert S.expand(sum(f[:6]))==S.expand(sum(f[6:]))==0
            assert all(sum(map(S.Rational,a[:6]))==sum(map(S.Rational,a[6:]))for a in m['states'])
            rec['speciesMassConservation']=True;rec['exactPoissonMeanZeroInverse']=True
        if m['id']=='nonlocal-aggregation-gradient':
            masses=list(map(S.Rational,['1/8','3/8','1/4','1/4']))
            assert all(S.expand(sum(masses[i]*f[2*i+a]for i in range(4)))==0 for a in range(2))
            rec['weightedCenterConservation']=True
        checks.append(rec);out.append(m)
    return out,checks
if __name__=='__main__':
    m,c=generate();(BASE/'catalog.json').write_text(json.dumps(m,ensure_ascii=False,separators=(',',':'))+'\n')
    (BASE/'model-checks.json').write_text(json.dumps(c,indent=1)+'\n');print(json.dumps(c,indent=1))
