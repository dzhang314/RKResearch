"""Finite-quotient certificates for the actual regular-side normalized strict rows.
Only original native data and the preceding regular-clock certificates are inputs.
Each gate uses degree-bounded residues, not rational-function sample points."""
from pathlib import Path
import importlib.util,sys,os,ast,re
from flint import fmpz_poly as Z,nmod_poly as F
original=Path(os.environ.get('RK_RATIO_LEAN',Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'))
guard=Path(os.environ.get('RK_GUARD_RATIO_LEAN',original))
# Formula order follows openingAdj, fourthPair, cramerPair, fifthFromLower, solvedRow.
nodes0=[
 ('t','g*v',None),('h','a-g',None),('beta','1+2*v-v*v',None),('slope','3*v-2',None),
 ('feed','4*v-beta*(2-v)',None),('adj','2*t*slope','feed'),
 ('divisor','(2*t-h)*(4*h-2*beta*(2*g-2*t+adj))-(8*t-adj-2*h)*(2*h-beta*(2*g-t))',None),
 ('fh','h*(beta*(g*g)-g*g-2*g*h+h*h)',None),
 ('m31','(0-(8*t-adj-2*h))*fh','t*divisor'),('m32','(2*t-h)*fh','t*divisor'),
 ('m20','2*t-adj',None),('m30','h-m31-m32',None)]
basic={'g':'([0,1] : ZP)','v':'oppositeValue','a':'aResidue','x':'xResidue','w':'h00Residue','hop':'h10Residue','mark':'h10aResidue'}
def literal(n):return '['+','.join(str(int(k))for k in n)+']'
def datum(path,key):return ast.literal_eval(re.search(r'^def '+key+r' : ZP\s*:=\s*(.*)$',path.read_text(),re.M)[1])
def lift(FP):return Z([int(t)for t in FP])
def l1(z):return sum(abs(int(i))for i in z)
def refs(z):
 return list(dict.fromkeys(t.id for t in ast.walk(ast.parse(z,mode='eval').body) if isinstance(t,ast.Name)))
def term(z,names):
 def T(n):
  if isinstance(n,ast.Constant):return f'(.const {n.value})'
  if isinstance(n,ast.Name):return f'(.var {names.index(n.id)})'
  return '('+{ast.Add:'.add',ast.Sub:'.sub',ast.Mult:'.mul'}[type(n.op)]+' '+T(n.left)+' '+T(n.right)+')'
 return T(ast.parse(z,mode='eval').body)
def val(z,db):
 def T(n):
  if isinstance(n,ast.Constant):
   a=Z([n.value]);return a,l1(a)
  if isinstance(n,ast.Name):
   a=db[n.id];return a,l1(a)
  a,b=T(n.left);c,d=T(n.right)
  if isinstance(n.op,ast.Add):return a+c,b+d
  if isinstance(n.op,ast.Sub):return a-c,b+d
  return a*c,b*d
 return T(ast.parse(z,mode='eval').body)
def job(nodes):
 for key,ne,de in nodes:
  names=list(dict.fromkeys(refs(ne)+([]if de is None else refs(de))))
  yield key,ne,de,names
def generic(dest,nodes,section="Regular"):
 s='''module

public import RKCert.ReviewedNative.ScalarFibreGuardedVector

@[expose] public section
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded.RegularRows
'''
 for key,ne,de,names in job(nodes):
  s+=f'def {key}N : Term {len(names)}:={term(ne,names)}\n'
  if de is not None:s+=f'def {key}D : Term {len(names)}:={term(de,names)}\n'
 (dest/('SDIRK8Guarded'+section+'RowsTerms.lean')).write_text((s+'\nend RKResearch.Certified.Graded.ScalarFibreReduction.Guarded.RegularRows\n').replace('Guarded.RegularRows','Guarded.'+section+'Rows'))
def generate(dest,u,nodes=nodes0,p=1009,section="Regular",extra=None):
 extra={}if extra is None else extra
 nn=['One','Two'][u-1];ns='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre'+nn+'.'+section+'Rows'
 pre='RKCert.ReviewedNative.SDIRK8Guarded'+nn
 root=f'open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.{nn}\nopen ScalarFibreReduction ScalarFibreReduction.Guarded\nopen ScalarFibreReduction.Guarded.RegularRows\nlocal notation "val" => IntegerPolyRootReplay.eval\n'
 if section!='Regular':root=root.replace('Guarded.RegularRows','Guarded.'+section+'Rows')
 def prefix(im):return 'module\n\n'+''.join('public import '+s+'\n'for s in im)+'\n@[expose] public section\nnamespace '+ns+'\n'+root
 def save(k,s): (dest/('SDIRK8Guarded'+nn+section+k+'.lean')).write_text(s+'\nend '+ns+'\n')
 def fp(z):return F([int(t)%p for t in z],p)
 DB={'g':Z([0,1]),'v':Z(datum(guard/f'SDIRK8Guarded{nn}RatioValue.lean','oppositeValue'))}
 for k,sd,z in [('a','ClockA','aResidue'),('x','ClockX','xResidue'),('w','PencilH00','h00Residue'),('hop','PencilH10','h10Residue'),('mark','PencilH10A','h10aResidue')]:DB[k]=Z(datum(guard/f'SDIRK8Guarded{nn}{sd}.lean',z))
 for k,(_,loc,defn) in extra.items():DB[k]=Z(datum(loc,defn))
 D=fp(datum(original/f'SDIRK8SingularProjection{nn}Data.lean','diagonal'));d=lift(D);ds=prefix([pre+'ClockA',pre+'ClockX','RKCert.ReviewedNative.SDIRK8Guarded'+section+'RowsTerms']+([]if not extra else [pre+'RegularData']))
 def witness(E,b,target,tag):
  A,rem=divmod(fp(target-E),D);assert not rem
  A=lift(A);z=d*A+E-target;J=z//p;assert p*J==z
  B=2**(l1(d)*l1(A)+b+l1(target)+p*l1(J)+17).bit_length()
  return f'def {tag} : Witness:=⟨{literal(A)},{literal(J)},{B}⟩\n'
 for key,ne,de,names in job(nodes):
  vz='!['+','.join(extra[x][0]if x in extra else basic.get(x,x+'Res')for x in names)+']'
  n,nb=val(ne,DB);gate=prefix([pre+section+'Data'])
  nt=key+'N';dt=key+'D';z=key+'Res';k=len(names);inputs=key+'Args'
  gate+=f'\ndef {inputs} : Fin {k}→ZP:={vz}\n'
  st='set_option maxRecDepth 24576 in\nset_option maxHeartbeats 4000000 in\n'
  common=f'{{A K Q : Type*}} [CommRing A] [Field K] [CommRing Q] {{f : A→+*K}} {{q : A→+*Q}}\n    (B : Context 1009 diagonal f q) (y : Fin {k}→K)\n    (hy : ∀i,Presented f q (y i) (val ({inputs} i) B.residue))'
  if de is None:
   o=lift(fp(n)%D);gate+=witness(n,nb,o,key+'W')+st+f'theorem {key}Check : {key}W.check 1009 diagonal {z} ({nt}.substitute {inputs})=true:=by decide\n'
   gate+=f'theorem {key}Value {common} :\n    Presented f q ({nt}.value y) (val {z} B.residue):=\n  polynomial_gate B.residue B.characteristic B.vanishes y {inputs} hy {nt} {key}W {key}Check\n'
  else:
   den,bd=val(de,DB);G,I,_=fp(den).xgcd(D);assert G==1,(nn,key,G)
   i=lift(I%D);o=lift((fp(n)*fp(i))%D);iv=key+'Inv'
   gate+=f'def {iv} : ZP:={literal(i)}\n'+witness(i*den,l1(i)*bd,Z([1]),key+'InvW')+witness(o*den-n,l1(o)*bd+nb,Z([]),key+'CrossW')
   gate+=st+f'theorem {key}InvCheck : {key}InvW.check 1009 diagonal [1] (.times (.atom {iv}) ({dt}.substitute {inputs}))=true:=by decide\n'
   gate+=st+f'theorem {key}CrossCheck : {key}CrossW.check 1009 diagonal [] (.minus (.times (.atom {z}) ({dt}.substitute {inputs})) ({nt}.substitute {inputs}))=true:=by decide\n'
   gate+=f'theorem {key}Value {common} :\n    Presented f q ({nt}.value y/{dt}.value y) (val {z} B.residue):=\n  rational_gate B.residue B.characteristic B.vanishes y {inputs} hy B.reflects {nt} {dt} {key}InvW {key}CrossW {key}InvCheck {key}CrossCheck\n'
  DB[key]=o;ds+=f'def {z} : ZP:={literal(o)}\n';save(key[0].upper()+key[1:],gate)
 save('Data',ds);print(f'phase {u}, full degree {D.degree()} algebra mod {p}: {len(nodes)} denominators/integer-expression outputs verified')
 return DB
if __name__=='__main__':
 dst=Path(sys.argv[1]);dst.mkdir(parents=True,exist_ok=True);generic(dst,nodes0)
 for u in (1,2):generate(dst,u)
