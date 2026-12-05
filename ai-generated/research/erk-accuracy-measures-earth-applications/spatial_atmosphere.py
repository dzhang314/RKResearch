"""New prespecified source holdout: atmospheric subtypes, ocean acoustics and spatial IVPs.
Experiments are local regular segments of source equations, not complete calibrated climate or stellar simulations.
"""
from pathlib import Path
from decimal import Decimal,localcontext
import argparse,sys,json,gzip,math,hashlib,statistics as st,multiprocessing
from collections import defaultdict
from earth_atlas import pi
S=[]
def add(id,domain,subtype,source,why,x,init,h,eq,aux=(),tags=()):
    S.append(dict(id=id,domain=domain,subtype=subtype,source=source,why=why,variables=x.split(),x0=init,h=h,equations=eq,aux=aux,tags=tags,duplicate_group=id))
atm='atmospheric processes';water='geophysical fluids, waves and ice';star='stellar and optical structure'
add('cbl-entrainment',atm,'turbulent inversion and entrainment','https://journals.ametsoc.org/view/journals/atsc/59/23/1520-0469_2002_059_3340_eimlpi_2.0.co_2.xml','Sharp inversion/mixed-layer budgets. Fixed surface heat flux=1/2, entrainment ratio=1/5, lapse=3/4, no subsidence or advection; closure -we*jump=-B F0. Height/theta/jump share affine invariant theta+jump-lapse*h.','height theta jump',['1','1/4','1/2'],'1/32',['we','heat','3*we/4-heat'],[('we','1/(10*jump)'),('heat','3/(5*height)')],['autonomous','rational','mixed-layer'])
add('kohler-aerosol-hygroscopic-growth',atm,'microphysical condensational activation','https://acp.copernicus.org/articles/7/1961/2007/','Petters–Kreidenweis Eq. 6, saturated ratio for wet/dry diameter; combine with standard diffusion growth dr/dt=G(S-Se)/r (pyrcel scientific documentation). Dry radius normalized to 1, curvature=1/10, hygroscopicity 1/2 and constant S=1.01. This is one non-equilibrium particle at externally held vapor conditions, not an entire cloud parcel.','wet',['3/2'],'1/32',['(101/100-se)/wet'],[('aw','(wet**3-1)/(wet**3-1/2)'),('se','aw*exp(1/(10*wet))')],['autonomous','positive','exponential'])
# Brownian continuum coagulation (normalized equal-size rate=1): K=(r_i+r_j)(1/r_i+1/r_j)/4, r_i=i^(1/3).
# Six integer-volume bins; suppress collisions exceeding maximum. Mass is conserved exactly;
# this is a *truncated* projection, not claims for the unbounded aerosol equation.
n=6;rr=[]
with localcontext() as d:
    d.prec=90
    for i in range(1,n+1):rr.append(Decimal(i)**(Decimal(1)/3))
    aux=[]
    for i in range(1,n+1):
        for j in range(i,n+1-i):
            k=(rr[i-1]+rr[j-1])*(1/rr[i-1]+1/rr[j-1])/4
            aux.append((f'k{i}{j}',str(int((k*Decimal(10)**70).to_integral_value()))+'/10**70'))
eq=[]
for k in range(1,n+1):
    plus='+'.join(f'k{min(i,k-i)}{max(i,k-i)}*n{i}*n{k-i}/2' for i in range(1,k)) or '0'
    loss='+'.join(f'k{min(k,j)}{max(k,j)}*n{k}*n{j}' for j in range(1,n+1-k)) or '0'
    eq.append('('+plus+')-('+loss+')')
add('smoluchowski-brownian-aerosol',atm,'particle coagulation across size bins','https://doi.org/10.1016/0021-9797(79)90289-3','Gelbard–Seinfeld discrete aerosol general dynamic equation, coagulation only. Continuum Brownian kernel, conserved bin mass; radius cube roots rounded once to 70 decimal places in the rates. Grid choice is NOT a new mechanism.',' '.join('n'+str(k) for k in range(1,n+1)),['1','1/4','1/10','1/20','1/32','1/64'],'1/16',eq,aux,['autonomous','quadratic','conservative','sectional'])
add('saturated-parcel-lapse',atm,'pseudoadiabatic pressure ascent','https://unidata.github.io/MetPy/latest/api/generated/metpy.calc.moist_lapse.html','Pressure-coordinate pseudoadiabatic lapse, using constant-L Clausius–Clapeyron liquid saturation (not all MetPy thermodynamic approximations). p=100000−10000t Pa, temperature in K, representative constants. This is not an autonomous chemistry law in time.','temp',['5863/20'],'1/8',['-10000*(287*temp+2500000*mix)/(press*(1004+2500000**2*eps*mix/(287*temp**2)))'],[('press','100000-10000*t'),('eps','311/500'),('vapor','(3056/5)*exp((2500000/461)*(20/5463-1/temp))'),('mix','eps*vapor/(press-vapor)')],['nonautonomous','thermodynamic','pressure-coordinate'])
# Frozen-base isothermal shallow ice: H_t=M-div q, q=-Gamma H^(n+2)|grad s|^(n-1)grad s.
n=5;hh=[f'ice{i}' for i in range(n)];bed=['0','1/8','1/10','-1/16','0'];aux=[]
for i in range(n):aux.append((f's{i}',hh[i]+'+('+bed[i]+')'))
for i in range(n-1):aux.append((f'f{i}',f'-((ice{i}+ice{i+1})/2)**5*(s{i+1}-s{i})**3/2'))
eq=[f'1/100+{("f"+str(i-1)) if i else "0"}-{("f"+str(i)) if i<n-1 else "0"}' for i in range(n)]
add('shallow-ice-flux',water,'viscous ice-thickness transport','https://doi.org/10.3189/172756505781829449','Bueler et al. (2005), shallow-ice approximation: Glen exponent 3, Gamma=1/2, unit cell spacing, uniform accumulation and zero boundary fluxes. Fixed rough bed. This is not a new mesh of the sea-ice enthalpy/freezing model.',' '.join(hh),['3/4','1','6/5','4/5','7/10'],'1/8',eq,aux,['autonomous','semidiscrete','nonlinear-flux'])
add('hydrothermal-integral-plume',water,'steady thermal buoyancy entrainment','https://doi.org/10.1098/rspa.1956.0011','Morton–Taylor–Turner top-hat integral model for a buoyant thermal plume in a quiescent stratified fluid, normalized Q,M,B fluxes. Along height: Qdot proportional to sqrt(M), Mdot=BQ/M, Bdot=-N²Q. This tests a smooth water-temperature driven near-source branch, not a dispersion model.','volume mom buoy',['1','1','1/2'],'1/16',['sqrt(mom)/5','buoy*volume/mom','-volume/8'],tags=['autonomous','positive','spatial-coordinate'])
add('ocean-acoustic-ray',water,'refractive ray propagation','https://oalib-acoustics.org/website_resources/Rays/GeneralDescription.pdf','BELLHOP ray equations recast in range/depth/angle for stratification: dr/ds=cos θ, dz/ds=sin θ, θdot=−(dc/dz)cos θ/c. Normalized Munk-type analytic profile c=1+eps(z+exp(-z)-1), z is centered nondimensional depth, smooth without boundaries. Horizontal slowness cos θ/c is invariant.','range depth angle',['0','1/2','1/3'],'1/8',['cos(angle)','sin(angle)','-(1-exp(-depth))*cos(angle)/(8*speed)'],[('speed','1+(depth+exp(-depth)-1)/8')],['autonomous','geometric','spatial-coordinate'])
add('tov-relativistic-star',star,'relativistic hydrostatic structure','https://doi.org/10.1103/PhysRev.55.374','Oppenheimer–Volkoff relativistic hydrostatic mass/pressure equations in G=c=1 units, closed with illustrative self-bound linear EOS epsilon=1/8+3p (not the original cold Fermi EOS). Local off-center segment r=1/2+t, nonsingular r>2m. Tests radial IVP, not a shooting solution for a complete star.','mass pres',['1/80','1/20'],'1/64',['fourpi*radius**2*density','-(density+pres)*(mass+fourpi*radius**3*pres)/(radius*(radius-2*mass))'],[('fourpi','4*('+pi+')'),('radius','1/2+t'),('density','1/8+3*pres')],['nonautonomous','spatial-coordinate','nonlinear-rational'])
add('parker-solar-wind',star,'steady transonic wind','https://doi.org/10.1086/146579','Parker (1958) steady isothermal wind velocity with sound speed 1, GM=2. Regular supersonic local radial segment, r=2+t, not a numerical transonic-point crossing or whole solar atmosphere.','speed',['3/2'],'1/8',['(2/radius-2/radius**2)/(speed-1/speed)'],[('radius','2+t')],['nonautonomous','spatial-coordinate','regular-supersonic'])
add('stokes-polarized-transfer',star,'polarized radiative transfer along a ray','https://doi.org/10.3847/1538-4357/aab3d9','Janett et al. four-component Stokes emission minus propagation K I. Set etaI=1, rotating etaQ,U, etaV=0, rhoV,U varying with path. Matrix factors at different positions do not commute; all b-series are not captured by a single scalar stability polynomial. Profiles illustrative and absorption-dominated.','intensity q u v',['1','1/5','1/10','0'],'1/8',['1/2-intensity-eq*q-eu*u','-eq*intensity-q-rv*u+ru*v','-eu*intensity+rv*q-u','-ru*q-v'],[('eq','cos(t)/4'),('eu','sin(t)/4'),('rv','1/2+t/10'),('ru','cos(t)/5')],['nonautonomous','linear-in-state','noncommuting','spatial-coordinate'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--tables-dir',type=Path);p.add_argument('--atlas-dir',type=Path);p.add_argument('--out-dir',type=Path);p.add_argument('--workers',type=int,default=3);p.add_argument('--manifest',action='store_true');args=p.parse_args()
    if args.manifest or not args.out_dir:print(json.dumps(S,ensure_ascii=False,indent=1));sys.exit(0)
    sys.path[:0]=[str(args.tables_dir.resolve()),str(args.atlas_dir.resolve())]
    import local
    root=args.out_dir.resolve();root.mkdir(exist_ok=True,parents=True);local.BASE=root;local.S=S
    with multiprocessing.get_context('fork').Pool(args.workers) as pool:
        for row in pool.imap_unordered(local.run,range(len(S))):print(*row,flush=True)
    outs=[];ref={};sha=hashlib.sha256()
    for s in S:
        k=s['id'];data=gzip.decompress((root/'cache'/(k+'.json.gz')).read_bytes());sha.update(k.encode()+b'\0'+data+b'\0')
        r,rr,h,f=json.loads(data);assert not f;by=defaultdict(list)
        ref[k]=dict(ref=max(a[2] for a in rr),dop853=max(a[3] for a in rr),hits=len(h),failures=len(f))
        for row in r:by[row[1],row[4]].append(row)
        for (m,q),rs in sorted(by.items()):outs.append([k,m,q,len(rs)]+[float(f'{st.median(row[j] for row in rs):.10g}') for j in (5,6,7,8,9)])
    agg={'columns':['id','method','bits','n_successful_local','median_trunc','median_coeff','median_initial','median_arithmetic','median_total'],'data':outs,'reference':ref,'raw_sha256_uncompressed':sha.hexdigest()}
    (root/'catalog.json').write_text(json.dumps(S,indent=1)+'\n')
    with gzip.GzipFile(root/'aggregates.json.gz','wb',mtime=0) as out:out.write(json.dumps(agg,allow_nan=False,separators=(',',':')).encode())
