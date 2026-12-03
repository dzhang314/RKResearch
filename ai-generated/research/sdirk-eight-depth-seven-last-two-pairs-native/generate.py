"""Regenerate the literal six-sample quintic pair and original-field Bezout checks."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import sys
pk=Path(__file__).resolve().parent.parent/'sdirk-eight-five-signed-suffix-calibration-native'
sys.path.insert(0,str(pk))
em=SourceFileLoader('signed_five_generation',str(pk/'generate.py')).load_module()
for key,value in vars(em).items():
    if not key.startswith('_'):globals()[key]=value
import quintic_bank as tb
from functools import reduce
import json,sys
from operator import mul
from pathlib import Path
def product(v):return reduce(mul,v)
def vdef(n,ps):
    return 'def '+n+' : Fin '+str(len(ps))+'→Atom\n'+''.join('  | '+str(i if i+1<len(ps) else '_')+'=>'+dat(z)+'\n' for i,z in enumerate(ps))+'\n'
def build(out,Z):
    ys,xs,nus,rs,C,mu,Qpol,data,E,A,m,un,L,ac,F=tb.run()
    H='SDIRK8OneTwoQuintic';I='SDIRK8OneTwoBezout'

    assert tb.padd(tb.pmul(F[0],Z[:5]),tb.pmul(F[1],Z[5:]))==[tb.one]+[tb.Z0]*9
    h=header(['SDIRK8OneTwoClearedSquares','FiveAffineQuintic'])
    h+=vec('uConst',[p[0] for p in un])+vec('uSlope',[p[1] for p in un])
    for k in range(2):
        h+=vec(f'wSquare{k}',[f(36*x**k*n**2) for n,x in zip(nus,xs)])
        h+='def cSquare'+str(k)+' : Atom := '+dat(ac[k])+'\n'
        h+=vdef('squareF'+str(k),F[k])
    save(out,H+'Data',h)
    # Substitution only needs the same genuine quadratic U, with no evaluation
    # denominators involving the original product B.
    X=[ONE-name(f'yAtom {i}',v,T) for i,v in enumerate(Y)]
    a=name('sumA',A)
    NU=[name(f'nuAtom {i}',v)for i,v in enumerate(nus)]
    um=[name(f'uConst {i}',p[0])for i,p in enumerate(un)]
    us=[name(f'uSlope {i}',p[1])for i,p in enumerate(un)]
    m0=[name(f'biasMass {i}',p[0])for i,p in enumerate(m)]
    m1=[name(f'slopeMass {i}',p[1])for i,p in enumerate(m)]
    def onefile(i,s,deps=None):save(out,H+i,header(deps or [H+'Data'])+s)
    for i,v in enumerate(X):
        p=powe(v,2)-(GAM*v).co(4)+powe(GAM,2).co(2)
        tail='  dsimp only [x,y,earlyQuartic]\n  linear_combination e'
        onefile('Basis'+str(i),gate('uBase'+str(i),p*(powe(v,2)-a*v),um[i],
          goal=f'earlyQuartic g (sumA.value g) 0 (x g {i})=(uConst {i}).value g',tail=tail)+
          gate('uDirection'+str(i),p,us[i],goal=f'(x g {i})^2-4*g*(x g {i})+2*g^2=(uSlope {i}).value g',tail='  dsimp only [x,y]\n  linear_combination e'))
    for k in range(2):
        WK=[name(f'wSquare{k} {i}',f(36*xx**k*n**2)) for i,(xx,n)in enumerate(zip(xs,nus))]
        CK=name('cSquare'+str(k),ac[k]); FF=[name(f'squareF{k} {j}',v)for j,v in enumerate(F[k])]
        l2=[36,-216,432,-336,117,-18,1]
        tap=lambda t:powe(GAM,3).co(6)-(powe(GAM,2)*t).co(18)+(GAM*powe(t,2)).co(9)-powe(t,3)
        weight840=sumE([powe(GAM,6-j).co(c*(840//(j+k+1))*40320**2) for j,c in enumerate(l2)])
        xc=sumE([v*powe(xx,k)*tap(xx) for v,xx in zip(NU,X)]).co(840*12*40320)
        onefile('Constant'+str(k),gate(f'squareFixed{k}',weight840+xc,CK.co(840),goal=f'fixedSquare g {k}=cSquare{k}.value g',
          tail='  norm_num [fixedSquare,ClockPolynomialMoments.integral,ClockPolynomialMoments.read,squareCoeffs,Fin.sum_univ_succ,tap_coordinates,x,y,nu]\n  linear_combination (1/840:K)*e'))
        for i,wi in enumerate(WK):
            onefile('Weight'+str(k)+str(i),gate(f'weightSquare{k}{i}',(powe(X[i],k)*powe(NU[i],2)).co(36),wi,
              goal=f'36*(x g {i})^{k}*(nu g {i})^2=(wSquare{k} {i}).value g',
              tail='  dsimp only [x,y,nu]\n  linear_combination e'))
        sub0='(fun i=>(biasMass i).value g) (fun i=>(slopeMass i).value g) (fun i=>(uConst i).value g) (fun i=>(uSlope i).value g)'
        for s in range(6):
            ms=[l+r.co(s) if s else l for l,r in zip(m0,m1)];uv=[l+r.co(s) if s else l for l,r in zip(um,us)]
            lhs=CK*product(ms)+sumE([WK[i]*product([p if i!=j else uv[j] for j,p in enumerate(ms)])for i in range(5)])
            rhs=sumE([e.co(s**j) for j,e in enumerate(FF)])
            onefile(f'Sample{k}{s}',gate(f'sampleSquare{k}{s}',lhs,rhs,goal=
               f'FiveAffineQuintic.terms (cSquare{k}.value g) (fun i=>(wSquare{k} i).value g) {sub0} {s}='+
               f'FiveAffineQuintic.powerRead (fun i=>(squareF{k} i).value g) {s}',
               tail='  norm_num [FiveAffineQuintic.terms,FiveAffineQuintic.aff,FiveAffineQuintic.choose,FiveAffineQuintic.powerRead,Fin.sum_univ_succ,Fin.prod_univ_succ]\n  linear_combination e'))
    for i,p in enumerate(Z):
        save(out,I+'Data'+str(i),header([H+'Data'])+'\nset_option maxRecDepth 8192 in\ndef bez'+str(i)+' : Atom := '+dat(p)+'\n')
    ZN=[name('bez'+str(i),z)for i,z in enumerate(Z)]
    fn=[[name(f'squareF{k} {i}',v)for i,v in enumerate(row)]for k,row in enumerate(F)]
    for j in range(10):
        col=[(i,fn[i//5][j-i%5]*z)for i,z in enumerate(ZN) if 0<=j-i%5<=5]
        lhs=sumE([v for _,v in col]);b=1 if j==0 else 0
        save(out,I+str(j),header([I+'Data'+str(i) for i,_ in col])+
            gate('squareUnit'+str(j),lhs,ONE.co(b),goal=lhs.stmt+'='+str(b),tail='  linear_combination e'))
    print('original affine fits',10,'fixed square constants',2,'normalized square weights',10,'six-sample matches',12,'full original-field Bezout coefficients',10)
if __name__=='__main__':
    from wedge import certificate
    out=Path(sys.argv[1]);assert out.is_dir() and not any(out.iterdir())
    F=tb.run()[-1]
    z,w,_,_=certificate(F)
    inverse=iv(w)
    build(out,[f(a*inverse) for a in z])
