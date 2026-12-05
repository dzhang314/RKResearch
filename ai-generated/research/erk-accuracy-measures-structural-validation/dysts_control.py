"""Pinned third-party catalogue, a HOLDOUT (not independent fields or applications).
Read the public wheel as data: only straight-line arithmetic RHS kernels, no
third-party imports, decorators or executable package code. Fold exact polynomial
supports up to coordinate permutations for dim<=5, ignoring coefficient values;
explicit variants/lineages remain one cluster for weighting. Nonpolynomial
fingerprints are an audit aid, not proofs of inequivalence. See DYSTS.md.
"""
import ast,collections,itertools,hashlib,json,sys,zipfile,math,re,argparse
from pathlib import Path
import gmpy2 as g
import numpy as np
import sympy as sp
from scipy.stats import spearmanr
P=argparse.ArgumentParser();P.add_argument('wheel',type=Path);P.add_argument('--tables-dir',type=Path,default=Path(__file__).resolve().parent.parent/'erk-accuracy-measures-high-order-trajectory');P.add_argument('--output',type=Path);P.add_argument('--controls-dir',type=Path,default=None);P.add_argument('--jobs',type=int,default=1);args=P.parse_args()
sha='df162b28132d8147fce0b02bca22303c1080548b28d27486510e0152f446ccf5'
assert hashlib.sha256(args.wheel.read_bytes()).hexdigest()==sha
sys.path.insert(0,str(args.tables_dir));import tables as T
tabs=T.load();sc=json.loads((args.tables_dir/'scores.json').read_text())
# Frozen before ranking: five disparate published p5 methods plus two highly
# accurate published formulas from distinct families, nine published p5 if possible.
which=[m for m,v in tabs.items() if v['group']=='published' and v['p']==5]
if args.controls_dir:
    # The deliberately constructed p5 family is an additional *contrast* only,
    # not another published method in the independent-family panel.
    sys.path.insert(0,str(args.controls_dir))
    from broad_study import suite as controls_suite
    for m in ('ERK5 u=0.3','ERK5 u=10','ERK5 u=3/10,alpha=1/1500'):
        p,(A,b)=controls_suite[m]
        tab=T.table([[g.mpq(str(q)) for q in row[:i]] for i,row in enumerate(A)],[g.mpq(str(q)) for q in b])
        tabs[m]={'p':p,'family':'parametric ERK5','group':'stress control','tab':tab}
        sc[m]=T.analyze(tabs[m]);which.append(m)
W=zipfile.ZipFile(args.wheel);metadata=json.loads(W.read('dysts/data/chaotic_attractors.json'))
tree=ast.parse(W.read('dysts/flows.py').decode());classes={z.name:z for z in tree.body if isinstance(z,ast.ClassDef)}
ops={'cos','sin','exp','sqrt','cosh','tanh','abs','sign','tan','heaviside','maximum'}
nonsmooth={'abs','sign','maximum','heaviside','min','max','If'}
class Ops:
    def __init__(self,mod):
        self.mod=mod
    def __getattr__(self,k):
        if k=='pi':return self.mod.pi if self.mod is sp else g.const_pi()
        if k in ('abs','sign','maximum','heaviside'):
            if self.mod is sp:return {'abs':sp.Abs,'sign':sp.sign,'maximum':sp.Max,'heaviside':sp.Heaviside}[k]
            return {'abs':abs,'sign':g.sign,'maximum':max,'heaviside':lambda a,b:int(a>0) if a else b}[k]
        if k not in ops:raise ValueError(k)
        return getattr(self.mod,k)
class Scalar(ast.NodeTransformer):
    def visit_Constant(self,n):
        if type(n.value)==float:return ast.copy_location(ast.Call(func=ast.Name(id='real',ctx=ast.Load()),args=[ast.Constant(repr(n.value))],keywords=[]),n)
        return n
allowed={ast.Name,ast.Load,ast.Store,ast.BinOp,ast.Mult,ast.Assign,ast.Sub,ast.Constant,ast.Add,ast.Pow,ast.Div,ast.Attribute,ast.Return,ast.Tuple,ast.Call,ast.UnaryOp,ast.USub,ast.AugAssign,ast.If,ast.Compare,ast.Gt,ast.Lt}
def compile_rhs(node,module):
    body=[]
    for expr in node.body:
        for q in ast.walk(expr):
            if type(q) not in allowed:raise ValueError('unsupported '+type(q).__name__)
            if isinstance(q,ast.Attribute) and not(isinstance(q.value,ast.Name) and q.value.id=='np' and q.attr in ops|{'pi'}):raise ValueError('attribute '+q.attr)
            if isinstance(q,ast.Call) and isinstance(q.func,ast.Name) and q.func.id not in ('max','min','abs'):raise ValueError('call '+q.func.id)
            if isinstance(q,ast.Name) and q.id.startswith('_'):raise ValueError('private attr')
        body.append(Scalar().visit(ast.parse(ast.unparse(expr)).body[0]))
    ret=ast.FunctionDef(name='rhs',args=node.args,body=body,decorator_list=[],returns=None,type_comment=None)
    ns={'__builtins__':{},'np':Ops(module),'real':sp.Rational if module is sp else g.mpfr,'min':sp.Min if module is sp else min,'max':sp.Max if module is sp else max,'abs':sp.Abs if module is sp else abs}
    ast.fix_missing_locations(ret);exec(compile(ast.Module(body=[ret],type_ignores=[]),'<allowlisted scalar ODE>','exec'),ns)
    return ns['rhs']
def attr(n):return sorted({q.attr for s in n.body for q in ast.walk(s) if isinstance(q,ast.Attribute)})
# A numerical signature on an application coordinate system is not a canonical
# form. For polynomial vector fields, coefficient-free monomial supports under
# all variable permutations provide a deliberately conservative template family.
def fingerprint(node,d,params):
    if any(isinstance(q,(ast.If,ast.Compare)) for s in node.body for q in ast.walk(s)):return None
    # Bypass known transcendental kernels to avoid symbolic blow-up.
    if attr(node):return None
    if d>5:return None
    try:
        fun=compile_rhs(node,sp);pos=[a.arg for a in node.args.args];x=sp.symbols('x:'+str(d));tt=sp.Symbol('t')
        # Symbolic params preserve coefficient support; polynomial exponents that
        # depend on a parameter will be conservatively left unclassified.
        pp=[sp.Symbol(p) for p in pos[d+1:]];F=fun(*x,tt,*pp);F=[sp.Poly(a,*(x+(tt,))) for a in F]
        supports=[p.monoms() for p in F]
        def perm_form(q):
            return tuple(tuple(sorted(tuple(mon[k] for k in q)+(mon[-1],) for mon in supports[q[i]])) for i in range(d))
        s=min(perm_form(q) for q in itertools.permutations(range(d)))
        return hashlib.sha256(repr(s).encode()).hexdigest()[:16]
    except (ValueError,TypeError,sp.PolynomialError,ZeroDivisionError):return None

def field(n,md):
    bioE='CoevolvingPredatorPrey Blasius TurchinHanski HastingsPowell ForcedRosenzweigMacArthur McCannYodzis UpadhyayRai DengLoladze ArneodoVolterra RedQueen AzizAlaouiLeslieGower BateHilker BlasiusHuppertStone GilpinSpiral IntraguildPredation KlebanoffHastings SchefferDaphnia MacArthur'.split()
    phys='BetaCellBurster HindmarshRose ForcedFitzHughNagumo ForcedMorrisLecar ForcedWilsonCowan InertialFitzHughNagumo LarterBreakspear MarhlCalcium NaPKKMBurster QIFAdaptation ShenLarter ForcedMPR ExcitableCell CaTwoPlus CaTwoPlusQuasiperiodic'.split()
    econ='Finance Bouali Bouali2 DynasticCycle KeynesianGrowthCycle IteratedPrisonersDilemma'.split()
    earth='Lorenz Lorenz84 Lorenz96 AtmosphericRegime Hadley VallisElNino TimmermannJin DarukaDitlevsen IceAgeVdPDuffing RikitakeDynamo HideSkeldonAcheson Gissinger GlukhovskyDolzhansky Rucklidge RayleighBenard'.split()
    fluid='DoubleGyre BickleyJet ArnoldBeltramiChildress OscillatingFlow StokesDrop StretchTwistFold BlinkingRotlet BlinkingVortex LidDrivenCavityFlow InteriorSquirmer FluidTrampoline'.split()
    astro='HenonHeiles Hyperion OneZonePulsator IkeuchiTomita'.split()
    plasma='WindmiReduced RabinovichFabrikant Rabinovich SugamaHorton KarneyIonHeating DrivenAlfven ThreeWaveDecay TwoWaveParticle'.split()
    mech='DoublePendulum SwingingAtwood MooreSpiegel GearRattle SymmetricGyro AFMCantilever HopfChain ElectrostaticMEMS WattGovernor StickSlipOscillator ParametricPendulum DrivenPendulum Duffing ForcedVanDerPol RayleighDuffing UedaAkamatsu ShawVanDerPol NoseHoover ForcedToda'.split()
    optical='Laser ModulatedLossLaser InjectedLaser SaturableAbsorberLaser ArecchiFeedbackLaser PendularCavity LaserReduced'.split()
    elec='Chua MultiChua JerkCircuit AnishchenkoAstakhov Colpitts JosephsonRCL RfSquid WienBridge DoubleScrollJerk MuraliLakshmananChua CarrollRossler ChuaCubic DynamicHallInstability SpinValveOscillator PikovskyRabinovich'.split()
    chem='GlycolyticOscillation ForcedBrusselator KawczynskiStrizhak BelousovZhabotinsky IsothermalChemical WillamowskiRossler ForcedGlycolysis ConsecutiveReactionCSTR ConsecutiveAutocatalator GaspardNicolis HaimNickel KrischerElectrochemical MankinHudson ParallelAutocatalator ParallelReactionCSTR SugunaSinha'.split()
    for a,gr in [('ecosystems',bioE),('cellular dynamics',phys),('social/economic dynamics',econ),('Earth and climate',earth),('fluid kinematics',fluid),('astrophysics',astro),('plasma/waves',plasma),('mechanics and vibration',mech),('optics',optical),('electronic circuits/materials',elec),('chemical oscillator',chem)]:
        if n in gr:return a
    return 'mathematical dynamical systems or unassigned'
def subtype(n,fd):
    sub={
    'Sprott-style polynomial attractor':'SprottTorus SprottJerk SprottA SprottB SprottC SprottD SprottE SprottF SprottG SprottH SprottI SprottJ SprottK SprottL SprottM SprottN SprottO SprottP SprottQ SprottR SprottS SprottMore Halvorsen Dadras PehlivanWei JafariSprott Malasoma',
    'Lorenz-and-scroll normal forms':'Lorenz LorenzCoupled LorenzBounded LuChen LuChenCheng ZhouChen Chen ChenLee QiChen UnifiedChaotic YuWang YuWang2 WangChen WangSun LiuChen Sakarya Tigan Rucklidge RayleighBenard',
    'ENSO/ocean recharge':'VallisElNino TimmermannJin','atmospheric circulation':'Lorenz84 Lorenz96 AtmosphericRegime Hadley',
    'glacial cycles':'DarukaDitlevsen IceAgeVdPDuffing','geomagnetic dynamos':'RikitakeDynamo HideSkeldonAcheson Gissinger GlukhovskyDolzhansky',
    'coupled ionic gates':'ForcedMorrisLecar LarterBreakspear HindmarshRose InertialFitzHughNagumo ForcedFitzHughNagumo NaPKKMBurster BetaCellBurster',
    'neural mean-field':'QIFAdaptation ForcedMPR ForcedWilsonCowan','cytosolic calcium':'CaTwoPlus CaTwoPlusQuasiperiodic MarhlCalcium ShenLarter',
    'trophic webs':'HastingsPowell McCannYodzis UpadhyayRai AzizAlaouiLeslieGower BateHilker BlasiusHuppertStone IntraguildPredation KlebanoffHastings SchefferDaphnia ForcedRosenzweigMacArthur TurchinHanski',
    'coevolution/stoichiometry':'CoevolvingPredatorPrey RedQueen DengLoladze','3-species LV':'ArneodoVolterra GilpinSpiral',
    'stirred-tank reactions':'ConsecutiveReactionCSTR ParallelReactionCSTR MankinHudson','autocatalytic chemical':'ConsecutiveAutocatalator ParallelAutocatalator ForcedBrusselator GaspardNicolis BelousovZhabotinsky IsothermalChemical KawczynskiStrizhak WillamowskiRossler',
    'biochemical metabolism':'GlycolyticOscillation ForcedGlycolysis SugunaSinha','electrochemical surface':'KrischerElectrochemical HaimNickel',
    'gyres and mixers':'DoubleGyre BlinkingRotlet BlinkingVortex BickleyJet OscillatingFlow ArnoldBeltramiChildress StokesDrop StretchTwistFold LidDrivenCavityFlow',
    'Chua/jerk circuits':'Chua MultiChua ChuaCubic MuraliLakshmananChua CarrollRossler DoubleScrollJerk JerkCircuit',
    'driven oscillators':'Duffing UedaAkamatsu RayleighDuffing ForcedVanDerPol ShawVanDerPol DrivenPendulum ParametricPendulum',
    'laser medium and feedback':'Laser ModulatedLossLaser InjectedLaser SaturableAbsorberLaser ArecchiFeedbackLaser',
    'plasma waves':'RabinovichFabrikant Rabinovich DrivenAlfven ThreeWaveDecay TwoWaveParticle KarneyIonHeating',
    'mechanical constraints':'DoublePendulum SwingingAtwood SymmetricGyro WattGovernor','mechanical contact':'AFMCantilever GearRattle StickSlipOscillator',
    'geometric Hamiltonian':'HenonHeiles Hyperion','stellar evolution/ISM':'OneZonePulsator IkeuchiTomita'}
    for k,v in sub.items():
        if n in v.split():return k
    return fd+': other mechanisms'
def read(n):
    md=metadata[n];cls=classes[n];fd=field(n,md)
    row={'name':n,'field':fd,'subtype':subtype(n,fd),'citation':md.get('citation',''),'doi':md.get('doi'), 'baseline':cls.bases[0].id,'source':'dysts-1.0','dimension':len(md['initial_conditions'])}
    if n in ('SeasonalSIR',):raise LookupError('outside study scope')
    node=next((z for z in cls.body if isinstance(z,ast.FunctionDef) and z.name=='_rhs'),None)
    if node is None:raise LookupError('inherited/array RHS: no independent scalar implementation')
    pos=[k.arg for k in node.args.args];d=len(md['initial_conditions']);pars=md['parameters']
    if pos[d]!='t' or set(pos[d+1:])!=set(pars):raise LookupError('argument/metadata mismatch')
    if not all(isinstance(p,(int,float)) for p in pars.values()):raise LookupError('array parameters')
    fn=compile_rhs(node,g)
    row['possibleKink']=bool(set(attr(node))&nonsmooth or any(isinstance(k,(ast.If,ast.Compare)) or isinstance(k,ast.Name) and k.id in nonsmooth for s in node.body for k in ast.walk(s)))
    row['polySupport']=fingerprint(node,d,pars)
    return row,fn,md,pos
def worker(n):
    try: row,fn,md,pos=read(n)
    except (ValueError,LookupError,TypeError) as z:return {'name':n,'status':'excluded','reason':str(z)}
    try:
      with g.context(precision=224):
        pars=[g.mpfr(str(md['parameters'][p])) for p in pos[row['dimension']+1:]]; y=tuple(g.mpfr(str(x)) for x in md['initial_conditions'])
        def f(t,z):return fn(*z,t,*pars)
        d=len(y);h=g.mpfr(str(md['dt'])); norm=lambda x:g.sqrt(sum(i*i for i in x))
        if not h>0:raise ArithmeticError('zero dt')
        # No stability-polynomial or data-derived score used to tune h.
        # Two meshes per IVP, normalized by its original database time scale.
        def st(t0,y0,h,tab):
            A,b,c=tab;K=[]
            for rr,cc in zip(A,c):
                Y=[yi+h*sum((a*K[j][k] for j,a in rr),g.mpfr(0)) for k,yi in enumerate(y0)]
                K.append(f(t0+h*cc,Y))
            return tuple(yi+h*sum((a*K[j][k] for j,a in b),g.mpfr(0)) for k,yi in enumerate(y0))
        vals={}
        for m in which:
            p=tabs[m]['p'];tb=tabs_mp[m]
            per=[]
            for div in (1,2):
                hs=h/div;z=g.mpfr(0);one=st(z,y,hs,tb)
                two=st(hs/2,st(z,y,hs/2,tb),hs/2,tb)
                er=norm([a-b for a,b in zip(one,two)])
                # deterministic 224-bit floor flag; absolute cutoff relative to
                # state, recorded rather than ranked. This is a conservative filter.
                floor=norm(y)*g.mpfr(2)**-185
                estimate=er/((1-g.mpfr(2)**(-p))*hs**(p+1))
                if not g.is_finite(estimate) or er<=floor:per.append(None)
                else:per.append(float(estimate))
            vals[m]=per
        row.update(status='run',estimates=vals,dt=md['dt'])
    except (ValueError,ArithmeticError,TypeError,AttributeError,OverflowError,ZeroDivisionError,NameError) as z:row.update(status='unsupported',reason=str(z))
    return row
with g.context(precision=224):
    def prepare(tab):
        A,b=tab;return [[(j,g.mpfr(q)) for j,q in enumerate(r) if q] for r in A],[(j,g.mpfr(a)) for j,a in enumerate(b) if a],[g.mpfr(sum(r)) for r in A]
    tabs_mp={m:prepare(tabs[m]['tab']) for m in which}
if __name__=='__main__':
    if args.jobs>1:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(args.jobs) as pool: rows=pool.map(worker,sorted(metadata),chunksize=3)
    else:rows=[worker(n) for n in sorted(metadata)]
    ans={'wheelSHA':sha,'methods':which,'tableauTags':{m:{'family':tabs[m]['family'],'group':tabs[m]['group']} for m in which},'scores':{m:{k:sc[m][k] for k in ('chainError','relativeTreeLinf','treeL1','treeL2','treeLinf','branchedL2')} for m in which},'cases':rows}
    if args.output:args.output.write_text(json.dumps(ans,allow_nan=False,separators=(',',':'))+'\n')
    else:print(json.dumps(ans,allow_nan=False))
