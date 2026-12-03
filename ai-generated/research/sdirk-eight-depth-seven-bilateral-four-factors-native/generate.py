"""Recompute the degree-nine split and the two genuine affine-pair units."""
from fractions import Fraction
from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpq_poly as Q, fmpz_poly as Z
from math import gcd
import itertools, re, sys, json

axes=[(0,0),(1,0),(0,1),(1,1),(2,0),(2,1),(0,2),(1,2)]
def parse(S):
    src=(S/'SDIRK8CutTensorData.lean').read_text()
    atoms={int(k):Z(list(map(int,z.split(',')))) for k,z in re.findall(r'^def u(\d+) : ZP := \[([-0-9,]+)\]',src,re.M)}
    line=next(t for t in src.splitlines() if t.startswith('def s2345 :'))
    v=[atoms[int(i)]for i in re.findall(r'u(\d+)',line)]
    assert len(v)==28
    return v[:4],v[12:20],v[20:]
def tensors(S):
    a,b,c=parse(S);g=Z([0,1]);zero=Z([])
    def ac(q):return [2*q[0]+(g-1)*q[2],2*q[1]+(g-1)*q[3],3*q[2],3*q[3]]
    m,n=ac(b[:4]),ac(b[4:])
    aa=ac(a)+[zero]*4
    bb=[m[0],m[1],m[2]+n[0],m[3]+n[1],zero,zero,n[2],n[3]]
    def diag(q):return [2*q[0]-g*q[2],2*q[1]+3*q[2]-g*q[3],3*q[3]]
    m,n=diag(c[:4]),diag(c[4:])
    cc=[m[0],m[1],n[0],n[1],m[2],n[2],zero,zero]
    return aa,bb,cc
def build(repo,out):
    root=repo/'ai-generated';S=root/'lean/RKCert/ReviewedNative'
    t=tensors(S)
    orig=root/'research/sdirk-eight-depth-seven-bilateral-thirteen-diagonals/means.py'
    m=SourceFileLoader('bilateral_means_integer',str(orig)).load_module()
    def exacteq(P):
        return [Z([P.to_dict().get((k,i,j),0) for k in range(14)]) for i,j in axes]
    assert list(t)==[exacteq(m.F[i]) for i in (0,3,4)],'literal raw tensor mismatch'
    mod=Q(m.old['factors']['d9']);f=lambda x:Q(x)%mod
    def inv(p):
        d,v,_=f(p).xgcd(mod);assert d==1;return f(v)
    a,b,c=t
    H=f(-a[2]*inv(a[3]));K=f(-a[1]*inv(a[3]))
    assert H+K==1 and f(f(a[3])*H*K)==f(a[0])
    assert H.denom()==K.denom()==6
    def ZP(p):
        assert Q(p).denom()==1;return list(map(int,p))
    def vec(v):return '['+','.join(map(str,v))+']'
    head="""module

public import RKCert.ReviewedNative.BivariateClockRestriction

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral.Ninth
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals

"""
    lean=head+'def h : ZP:='+vec(ZP(6*H))+'\ndef k : ZP:='+vec(ZP(6*K))+'\n'
    entries=[]
    def fc(y,which,cl):
        r=6*cl
        return [f(sum(y[i]*[36,6*r,r*r][ax[which]] for i,ax in enumerate(axes) if ax[1-which]==j)) for j in range(3)]
    def unit(k,P,E):
        w=inv(P);n=int(w.denom());assert f(Q(P)*Q(ZP(w*n))-n)==0
        entries.append(('unit'+k,f'unitExpr {E} inv{k} {n}',n))
        return f'def inv{k} : ZP:={vec(ZP(w*n))}\n' + f'def den{k} : ℤ:={n}\n'
    lean+=unit('Pivot',a[3],'(.atom raw0.c11)')
    for which,cl,r in [(0,H,'First'),(1,K,'Second')]:
        B,C=fc(b,which,cl),fc(c,which,cl)
        assert B[2]==C[2]==0
        det=f(B[0]*C[1]-B[1]*C[0]);assert det
        op='h' if which==0 else 'k'
        lean+=unit(r,det,f'(cross (fix{r} {op} raw3) (fix{r} {op} raw4))')
    exprs={'split00':'(.minus (.coeff 36 (.atom raw0.c00)) (.times (.times (.atom raw0.c11) (.atom h)) (.atom k)))',
       'split10':'(.plus (.coeff 6 (.atom raw0.c10)) (.times (.atom raw0.c11) (.atom k)))',
       'split01':'(.plus (.coeff 6 (.atom raw0.c01)) (.times (.atom raw0.c11) (.atom h)))',
       'first3':'(fixFirst h raw3).c','first4':'(fixFirst h raw4).c',
       'second3':'(fixSecond k raw3).c','second4':'(fixSecond k raw4).c'}
    for name,e,n in entries:exprs[name]='('+e.replace(' '+str(n),' den'+name[4:])+')'
    lean+='def bigRadix : ℕ:='+str(2**1024)+'\n\n'
    for name,e in exprs.items():
        lean+='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 3000000 in\n'+f'theorem {name} : decodedCheck bigRadix 80 {e} d9=true := by decide\n\n'
    lean+='end RKResearch.Certified.Graded.IntegralWord.Bilateral.Ninth\n'
    if out is not None:(out/'SDIRK8BilateralNinthData.lean').write_text(lean)
    print('original tensor coefficients:',3*8,'; mean-substituted degree in diagonal at most',max(v.degree() for row in t for v in row))
    print('d9 split: primitive degree',mod.degree(),'clock denominator',H.denom(),'sum H+K=1; pivot unit')
    print('each fixed line: both y^2 or x^2 coefficients vanish; both branch determinant units; all residues exact')
    print('decoded finite checks',len(exprs))
if __name__=='__main__':build(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else None)
