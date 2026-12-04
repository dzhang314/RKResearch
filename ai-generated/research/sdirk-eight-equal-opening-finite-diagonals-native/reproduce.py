"""Generate the three native data/gate modules from the pinned published section.
Run with RK_RESEARCH_DIR pointing to ai-generated/research and one output directory argument.
"""
from pathlib import Path
from hashlib import sha256
import os,sys
from flint import fmpz_poly,nmod_poly
D=Path(os.environ['RK_RESEARCH_DIR'])
p=D/'sdirk-eight-equal-openings-single-clock-row-finite/section.py'
assert sha256(p.read_bytes()).hexdigest()=='bd1272c86912da75c011302c9b8cae20e7b051a6312cb6364a6a46fd7417d61c'
t=p.read_text().split('assert S.degree()==36')[0]
t=t.replace('from flint import nmod_poly','from flint import fmpz_poly,nmod_poly').replace('return nmod_poly(list(a),prime)','return fmpz_poly(list(a))')
m={};exec(compile(t,str(p),'exec'),m)
S,J=m['S'],m['J'];prime=1009
def mod(z):return nmod_poly([int(x)%prime for x in z],prime)
def lift(z):return fmpz_poly([int(x) for x in z])
g,A,B=mod(S).xgcd(mod(J));assert g==1
A,B=lift(A),lift(B)
Q,rem=divmod(A*S+B*J-1,prime);assert not rem
assert (S.degree(),J.degree(),A.degree(),B.degree(),Q.degree())==(36,404,403,35,439)
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
stem='SDIRK8FrontSection';ns='RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3'
def module(name,imports,body):
 p=out/(stem+name+'.lean')
 s='module\n\n'+''.join('public import RKCert.ReviewedNative.'+t+'\n'for t in imports)+'\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n\n'+body+'\nend '+ns+'\n'
 p.write_text(s);print(stem+name,len(s.encode()),sha256(s.encode()).hexdigest())
def expr(n,xx):
 v=[int(z)for z in xx];ss=[v[i:i+48]for i in range(0,len(v),48)]
 d=''.join('def '+n+str(i)+' : ZP := ['+','.join(map(str,c))+']\n'for i,c in enumerate(ss))
 return d+'def '+n+' : ZP := '+'++'.join(n+str(i)for i in range(len(ss)))+'\n'
vals=(S,J,A,B,Q);names=['clockS','clockN','bezA','bezB','carry']
module('BezoutData',['IntegerPackedExprEquality'],''.join(expr(n,xx)for n,xx in zip(names,vals)))
l1=lambda x:sum(abs(int(c))for c in x)
bound=l1(S)*l1(A)+l1(J)*l1(B)+1009*l1(Q)+1
assert bound.bit_length()==1206 and bound<1<<1216
blocks=[(n,'['+','.join(n+str(i) for i in range((len(z)+47)//48))+']')for n,z in zip(names,vals)]
defs=''.join('def '+n+'Blocks : List ZP := '+x+'\n'for n,x in blocks)
q="""set_option maxRecDepth 2048 in
theorem bezout_check : Chunked.check packedBase 1009 bezABlocks clockSBlocks bezBBlocks clockNBlocks carryBlocks=true := by decide

theorem bezout_value {R : Type*} [CommRing R] (x : R) :
    eval bezABlocks.flatten x*eval clockSBlocks.flatten x+eval bezBBlocks.flatten x*eval clockNBlocks.flatten x=1009*eval carryBlocks.flatten x+1 := by
  simpa only [Int.cast_ofNat] using Chunked.correct x bezout_check
"""
module('ChunkedBezoutGate',[stem+'BezoutData','IntegerChunkedBezout'],'def packedBase : ℕ := '+str(1<<1216)+'\n'+defs+'\n'+q)
P=m['pf'];Dr=m['df'];K=m['K'];ac=[m[x]for x in ['a','b','c']];rows=[m[x]for x in ['e','q1','q2']]
small=''.join(expr(n,v) for n,v in [('mass0',rows[0]),('minorOne',rows[1]),('minorTwo',rows[2])]+[(f'p{i}',z)for i,z in enumerate(P)]+[(f'd{i}',z)for i,z in enumerate(Dr)]+[(f'c{i}',z)for i,z in enumerate(ac)]+[(f'k{i}',z)for i,z in enumerate(K)])
small+=''.join('def '+name+' : Fin '+str(count)+'→ZP := !['+','.join(prefix+str(i)for i in range(count))+']\n'for name,count,prefix in [('pcoef',3,'p'),('dcoef',3,'d'),('core',3,'c'),('kcoef',7,'k')])
module('IntermediateData',['IntegerPackedExprEquality','SDIRK8PrimitiveClockRows'],small)
