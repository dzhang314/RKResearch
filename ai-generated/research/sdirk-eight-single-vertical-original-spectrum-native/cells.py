"""Generate the literal two-orientation cell proofs, using the published exact helper.
Arguments: packet1-research-dir, unique-parameters-dir, directory for Lean source output.
Both directions are checked by Lean against the same front-oriented polynomials.
"""
import sys,json,hashlib
from pathlib import Path

def mathdata(crossdir,uniquedir):
    w=Path(crossdir)/'crosswalk.py'
    assert hashlib.sha256(w.read_bytes()).hexdigest()=='f1fbc06c0938a6689fbba637d288d5d5ab2418e6c6248801403a2bd43647e6ca'
    old=sys.argv;sys.argv=['',str(uniquedir)]
    src=w.read_text();assert src.count('return [det(T),pol(M,T),pol(C,T)]')==1
    src=src.replace('return [det(T),pol(M,T),pol(C,T)]','return T,M,C')
    ns={'__name__':'make_table','__file__':str(w)}
    try:exec(src,ns)
    finally:sys.argv=old
    return ns

def dense(p):
    assert all(c==0 for a,b,c in p.d)
    return [[p.d.get((i,j,0),0) for i in range(1+max((a for a,b,c in p.d if b==j),default=-1))] for j in range(1+max((b for a,b,c in p.d),default=-1))]

def lean(p):return '['+','.join('.atom ['+','.join(map(str,l))+']' for l in dense(p))+']'

NS='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic'
commonopen='''open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
'''
def module(imps,body):
    return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+a+'\n' for a in imps)+'\n@[expose] public section\nnamespace '+NS+'\n'+commonopen+'\n'+body+'\nend '+NS+'\n'
def make(crossdir,uniquedir,out):
    ns=mathdata(crossdir,uniquedir);out=Path(out); kinds=['hop','mass','clock']; res=[]
    for x,xname in [(1,'One'),(2,'Two')]:
        front=ns['original'](x,True)
        rear=ns['original'](x,False)
        data=f'def data{xname} : Kind → Bool → Bool → Bool → Bivariate.Outer\n'
        for w,k in enumerate(kinds):
            for i in range(2):
                for j in range(2):
                    f=front[w][i][j]
                    r=rear[w][i][j] if w!=2 else rear[1][i][j]-rear[2][i][j]
                    assert f==(r if i==j else -r)
                    for l in range(2):
                        data+=f'  | .{k},{str(bool(i)).lower()},{str(bool(j)).lower()},{str(bool(l)).lower()} => {lean(f.slice_a(l))}\n'
        datan=f'SDIRK8SinglePaid{xname}Data'
        (out/(datan+'.lean')).write_text(module(['SDIRK8SingleVerticalSexticGeometry'],data))
        res.append(datan)
        for side in ['Front','Rear']:
            b=str(side=='Front').lower();r='g' if x==1 else '(2*g)'
            t,u=(r,'(v*g)') if side=='Front' else ('(v*g)',r)
            for k in kinds:
                for i in range(2):
                    n=f'SDIRK8SinglePaid{xname}{side}{k.capitalize()}{i}'
                    body='variable {K : Type*} [Field K] [CharZero K]\n\n'
                    for j in range(2):
                        i1=str(bool(i)).lower();j1=str(bool(j)).lower()
                        body+=f'''set_option maxHeartbeats 1500000 in
theorem read{xname}{side}{k.capitalize()}{i}{j} (g v a : K) :
    litCell {b} g {t} {u} a .{k} {i1} {j1} =
      Bivariate.value g v (data{xname} .{k} {i1} {j1} false) +
      a * Bivariate.value g v (data{xname} .{k} {i1} {j1} true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,data{xname},Bivariate.value,Packing.read,eval]
  ring

'''
                    (out/(n+'.lean')).write_text(module([datan],body));res.append(n)
    return res

if __name__=='__main__':
 for s in make(*sys.argv[1:]):print(s)
