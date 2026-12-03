"""Generate the 32 actual mass/hop entry proofs, four joins, and literal polynomial archive."""
from pathlib import Path
from itertools import product
from math import lcm
import argparse,hashlib,json
from exact import solve

r=Path(__file__).resolve().parent
src=r.parents[1]/'lean/RKCert/ReviewedNative'

def digest(s):return hashlib.sha256(s.encode()).hexdigest()
def ints(p):
 assert all(a.denominator==1 for a in p)
 return list(map(int,p))
def fmt(p):return '['+','.join(map(str,p))+']'
def gmul(x):return 'g' if x==1 else '(2*g)'
def boolean(i):return ('true' if i else 'false')
def arr(m):return [[ints(p)for p in row]for row in m]
def asum(p):return sum(map(abs,p))

def phase(x,y):
 b,k,t,e,co,d=solve(x,y);L=lcm(*(int(a.denominator)for p in co for a in p));n=d.degree()
 assert L>0
 a,q=[ints(L*p)for p in co]
 B,T=arr(b),arr(t)
 detBound=asum(T[0][0])*asum(T[1][1])+asum(T[0][1])*asum(T[1][0])
 mixBound=(asum(B[0][0])*asum(T[1][1])+asum(T[0][0])*asum(B[1][1])+
           asum(B[0][1])*asum(T[1][0])+asum(T[0][1])*asum(B[1][0]))
 cut=1<<(asum(a)*detBound+asum(q)*mixBound+L).bit_length()
 record={'x':x,'y':y,'mass':B,'clock':arr(k),'hop':T,'gates':list(map(ints,e)),
         'cofactors':[a,q],'constant':L,'power':n,'packingBase':cut}
 ns='RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase'+str(x)+str(y)
 stem='SDIRK8Vertical'+str(x)+str(y); files={};entries=[]
 def source(imports,body):
  return ('module\n\n'+''.join('public import RKCert.ReviewedNative.'+f+'\n'for f in imports)+
   'import Mathlib.Tactic.Ring\n\n@[expose] public section\n\nnamespace '+ns+'\n'+body+'\nend '+ns+'\n')
 for s,M,w in [('B',B,'[]'),('T',T,'[.hop g]')]:
  for i,j in product(range(2),repeat=2):
   name=s+str(i)+str(j);entries.append(stem+name)
   if (i,j)==(0,0):defs='cells,trace,frontMark,dualMark,twiceHop,slope,feedCoefficient'
   elif (i,j)==(0,1):defs='cells,signedOnly,frontList,dualMark,twiceHop,slope,feedCoefficient'
   elif (i,j)==(1,0):defs='cells,oneRead,rearList,frontMark,twiceHop,slope,feedCoefficient'
   else:defs='cells,frontList,rearList'
   body='open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay\nvariable {K : Type*} [Field K] [CharZero K]\n\n'
   body+=('set_option maxHeartbeats 1000000 in\ntheorem '+name.lower()+' (g : K) : 40320*cells g '+gmul(x)+' '+gmul(y)+' '+w+' '+boolean(i)+' '+boolean(j)+'=\n'+
    '    eval '+fmt(M[i][j])+' g := by\n  norm_num ['+defs+',model,eval]\n  ring\n')
   files[stem+name]=source(['SDIRK8VerticalOriginalWords','IntegerPolyRootReplay'],body)
 body='open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n\n'
 for name,M in [('bPolys',B),('nPolys',T)]:
  body+='def '+name+' : Two ZP\n'
  for i,j in product(range(2),repeat=2):body+='  | '+boolean(i)+','+boolean(j)+'=>'+fmt(M[i][j])+'\n'
  body+='\n'
 body+=('def p : ZP := '+fmt(a)+'\ndef q : ZP := '+fmt(q)+'\ndef L : ℤ := '+str(L)+'\n\n'+
 'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 1000000 in\n'+
 'theorem bezout : equalCheck '+str(cut)+' (combinationExpr p q bPolys nPolys) (.atom (shift [L] '+str(n)+'))=true := by decide\n\n'+
 'theorem impossible {K : Type*} [Field K] [CharZero K] (g : K) (ng : g≠0)\n'+
 '    (h : adaptedGates g '+gmul(x)+' '+gmul(y)+') : False := by\n'+
 '  apply coprime_exit g '+gmul(x)+' '+gmul(y)+' ng h bPolys nPolys p q L '+str(n)+' '+str(cut)+' (by decide)\n')
 for s in ['b','t']:
  body+='  · intro i j\n    cases i <;> cases j\n'
  for i,j in product(range(2),repeat=2):body+='    · exact '+s+str(i)+str(j)+' g\n'
 body+='  · exact bezout\n'
 files[stem+'Exit']=source(['SDIRK8VerticalGateBezout',*entries],body)
 return files,record

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);ap.add_argument('--archive',type=Path)
 args=ap.parse_args();out=args.out or src;cols=[]
 for x,y in product((1,2),repeat=2):
  mod,rec=phase(x,y);cols.append(rec)
  for nm,s in mod.items():
   f=out/(nm+'.lean')
   if args.out is not None:
    f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s)
   else:assert f.read_text()==s,f
  aggregate=''.join(n+' '+digest(s)+'\n'for n,s in sorted(mod.items()))
  print(f'{x}{y}: {len(mod)-1} original mass/hop cells + the unlocalized Bezout exit; source digest {digest(aggregate)}')
 outdata=json.dumps(cols,separators=(',',':'))+'\n'
 if args.archive:args.archive.write_text(outdata)
 else:assert (r/'originals.json').read_text()==outdata
 print('full three-matrix archive',len(outdata),'bytes SHA256',digest(outdata))
