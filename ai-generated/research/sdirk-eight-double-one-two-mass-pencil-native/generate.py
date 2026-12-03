"""Reduce true five-site mass read to a fixed sum and affine mass values; no actual mass or variable is divided out."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import sys
pk=Path(__file__).resolve().parent.parent/'sdirk-eight-five-signed-suffix-calibration-native'
sys.path.insert(0,str(pk))
em=SourceFileLoader('signed_five_generation',str(pk/'generate.py')).load_module()
for key,value in vars(em).items():
    if not key.startswith('_'):globals()[key]=value
import mass_bank as tb
def build(out):
    ys,xs,nus,rs,C,mu,Qpol,data,E,A,m,un,L,ac,F=tb.run()
    c0=[[tb.f(x**j) for x in xs] for j in range(4)]+[rs];v=tb.solve(list(zip(*c0)),[tb.f(x*r) for x,r in zip(xs,rs)])
    J=lambda j:tb.inte([tb.Z0]*j+[2*tb.g**2,-4*tb.g,tb.one],0)
    inv=iv(tb.dot(v[:4],[J(j+1) for j in range(4)]));p=[f(a*inv) for a in v[:4]];r0=f(-v[4]*inv);r1=inv
    assert [tb.dot(p,[J(j+k)for j in range(4)])for k in range(3)]==[tb.Z0,tb.one,A]
    cs=tb.solve(list(zip(*[[f(x**j)for x in xs]for j in range(5)])),rs);r4=iv(cs[4]);q=[f(z*r4) for z in cs[:4]]
    h=header(['SDIRK8SignedFiveLocalBank','SDIRK8QuarticMassFit'])
    def vec4(n,ps):return 'def '+n+' : Fin 4→Atom\n'+''.join('  | '+str(i if i<3 else '_')+'=>'+dat(z)+'\n'for i,z in enumerate(ps))+'\n'
    h+=vec4('sumPoly',p)+vec4('monicPoly',q)+vec('biasMass',[v[0]for v in m])+vec('slopeMass',[v[1]for v in m])
    for n,z in [('sumA',A),('rLin0',r0),('rLin1',r1),('monoScale',r4)]:h+=f'def {n} : Atom := '+dat(z)+'\n'
    save(out,'SDIRK8SignedFiveMassData',h)
    P=[name(f'sumPoly {j}',z)for j,z in enumerate(p)];Q4=[name(f'monicPoly {j}',z)for j,z in enumerate(q)]
    bias=[name(f'biasMass {j}',v[0]) for j,v in enumerate(m)];slope=[name(f'slopeMass {j}',v[1])for j,v in enumerate(m)]
    rr=[name(f'rAtom {i}',v)for i,v in enumerate(rs)];xx=[ONE-name(f'yAtom {i}',v,T) for i,v in enumerate(Y)]
    def ex(poly,t):return sumE([a*powe(t,j) for j,a in enumerate(poly)])
    a=name('sumA',A);c=name('rLin0',r0);d=name('rLin1',r1);e=name('monoScale',r4)
    terms=[]
    for j in range(5):
        terms.append(gate(f'cub{j}',ex(P,xx[j]),rr[j]*(c+d*xx[j]),goal=f'FiveSiteCardinal.cubicValue (fun i=>(sumPoly i).value g) (1-y g {j})=ratio g {j}*(rLin0.value g+rLin1.value g*(1-y g {j}))',tail='  unfold FiveSiteCardinal.cubicValue y ratio\n  linear_combination e'))
        terms.append(gate(f'monic{j}',powe(xx[j],4)+ex(Q4,xx[j]),e*rr[j],goal=f'(1-y g {j})^4+FiveSiteCardinal.cubicValue (fun i=>(monicPoly i).value g) (1-y g {j})=monoScale.value g*ratio g {j}',tail='  unfold FiveSiteCardinal.cubicValue y ratio\n  linear_combination e'))
    jsc=lambda k:ONE.co(840//(k+3))+GAM.co(-4*(840//(k+2)))+powe(GAM,2).co(2*(840//(k+1)))
    for k,ex0 in enumerate([ONE.co(0),ONE,a]):
        rhs=['0','1','sumA.value g'][k];fn=['(J g)','(fun i=>J g (i+1))','(fun i=>J g (i+2))'][k]
        terms.append(gate(f'cal{k}',sumE([t*jsc(i+k)for i,t in enumerate(P)]),ex0.co(840),goal=f'FiveSiteCardinal.fourRead (fun i=>(sumPoly i).value g) {fn}={rhs}',tail='  norm_num [FiveSiteCardinal.fourRead,J]\n  linear_combination (1/840:K)*e'))
    for vecV,nu,nname in [(bias,'biasMass','basis'),(slope,'slopeMass','slopes')]:
        for k in range(4):
            N=sumE([v*powe(x,k) for v,x in zip(vecV,xx)])
            rhs='J g '+str(k) if nname=='slopes' else f'J g ({k}+2)-sumA.value g*J g ({k}+1)'
            tar=jsc(k) if nname=='slopes' else jsc(k+2)-a*jsc(k+1)
            terms.append(gate(nname+str(k),N.co(840),tar,goal=f'FiveSiteCardinal.moment (fun i=>({nu} i).value g) (fun i=>1-y g i) {k}={rhs}',tail='  norm_num [FiveSiteCardinal.moment,Fin.sum_univ_succ,y,J]\n  linear_combination (1/840:K)*e'))
        terms.append(gate(nname+'Zero',sumE([u*v for u,v in zip(vecV,rr)]),ONE.co(0),goal=f'FiveSiteCardinal.moment (fun i=>({nu} i).value g*ratio g i) (fun i=>1-y g i) 0=0',tail='  norm_num [FiveSiteCardinal.moment,Fin.sum_univ_succ,ratio]\n  linear_combination e'))
    for v in range(0,len(terms),2):save(out,'SDIRK8SignedFiveMass'+str(v//2).zfill(2),header(['SDIRK8SignedFiveMassData'])+''.join(terms[v:v+2]))
    print('original weighted cubic/monic quartic, normalized moments and affine masses:',len(terms),'finite identities')
    print('pair sum',tb.fld(A),'; five biases',' '.join(tb.fld(v[0])[:16] for v in m),'; five slopes',' '.join(tb.fld(v[1])[:16] for v in m))
if __name__=='__main__':build(Path(sys.argv[1]))
