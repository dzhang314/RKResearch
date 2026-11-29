"""Emit sharded stock Lean arithmetic checks for actual literal A and readout."""
from hashlib import sha256
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import gzip,json,sys
literal,out=sys.argv[1:3]
with gzip.open(literal,'rb')as f:d=f.read()
assert sha256(d).hexdigest()=='69b89f8861c4f57bbd8ebeb6d7d8746247e6d981006801f894a7cb8564759a18'
D=json.loads(d);P=Path(out);P.mkdir(parents=True,exist_ok=True)
n=21
def trim(p):
    while p and not p[-1]:p.pop()
    return p
def coeff(p):return trim(list(map(F,p)))
def pair(t):return tuple(map(coeff,t))
def add(p,q):
    n=max(len(p),len(q));out=[F(0)]*n
    for i,x in enumerate(p):out[i]+=x
    for i,x in enumerate(q):out[i]+=x
    return trim(out)
def smul(p,s):return trim([s*a for a in p])
def addu(p,q):return tuple(add(a,b)for a,b in zip(p,q))
def sumPair(ps):
    s=([],[])
    for p in ps:s=addu(s,p)
    return s
def mkint(p,n):return [int(q*n)for q in p]
def denom(pairs):return lcm(*(t.denominator for p in pairs for z in p for t in z))
def ic(a):return '('+str(a)+')' if a<0 else str(a)
def showp(a):return '['+', '.join(map(ic,a))+']'
def showq(q):return '('+showp(q[0])+', '+showp(q[1])+')'
def natl(a):return '['+', '.join(map(str,a))+']'
def showrow(rows,d):return '⟨['+',\n  '.join(showq(tuple(mkint(p,d)for p in r))for r in rows)+'], '+str(d)+'⟩'
def showread(p,d):return '⟨'+showq(tuple(mkint(q,d)for q in p))+', '+str(d)+'⟩'
def block(s,imports):
    return (''.join('import '+i+'\n'for i in imports)+
        'namespace ERK12Native.Physical\nset_option maxRecDepth 15000\nset_option maxHeartbeats 0\n'+s+'\nend ERK12Native.Physical\n')
tP=coeff(D['t'])
cl=[([],[]),([F(1,3)],[]),([F(2,3)],[]),([F(1,2)],[]),([F(1)],[])]
cl+=[([F(1,2)],[F(k,2)])for k in (-1,1)]
cl+=[([F(1,2),F(k,2)],[])for k in (-1,1)]
cl+=[(add([F(1,2)],smul(tP,F(k,2))),[])for k in (-1,1)]
clk=[cl.index(pair(t))for t in D['c']]
A=[[pair(t)for t in a]for a in D['A']]
b=[pair(t)for t in D['b']]
assert all(sumPair(a)==cl[clk[i]]for i,a in enumerate(A))
T=[sumPair(p for j,p in enumerate(b)if clk[j]==i)for i in range(len(cl))]
assert all(T[i]==([],[])for i in (1,2,3))
assert all(T[i]==T[j] and not T[i][1]for i,j in ((0,4),(5,6),(7,8),(9,10)))
clkdef='def clk : Nat → Reading\n'+''.join(f'  | {i} => {showread(t,denom([t]))}\n'for i,t in enumerate(cl))+'  | _ => ⟨zpair,1⟩\n'
clkdef+='def code : List Nat := '+natl(clk)+'\n'
clkdef+='def cid (i : Nat) : Nat := code[i]?.getD 0\n'
clkdef+='theorem clockDenPos : (List.range 11).all (fun i=>decide (0 < (clk i).den))=true := by decide +kernel\n'
clkdef+='theorem codeBounds : code.length=21 ∧ (code.all (fun n=>decide (n<11)))=true := by decide +kernel\n'

clkdef+='theorem clockComplements : (addReading (clk 0) (clk 4)).eqCheck ⟨([1],[]),1⟩=true ∧ (addReading (clk 5) (clk 6)).eqCheck ⟨([1],[]),1⟩=true ∧ (addReading (clk 7) (clk 8)).eqCheck ⟨([1],[]),1⟩=true ∧ (addReading (clk 9) (clk 10)).eqCheck ⟨([1],[]),1⟩=true := by decide +kernel\n'
clkdef+='theorem cidBound (i : Nat) (h : i<21) : cid i<11 := by\n'
clkdef+='  have e : '+' ∨ '.join(f'i={i}'for i in range(21))+' := by omega\n'
clkdef+='  rcases e with '+'|'.join('rfl'for _ in range(21))+' <;> decide +kernel\n'
(P/'ClockData.lean').write_text(block(clkdef,['LiteralCore','RootData']))
for i,row in enumerate(A):
    nm=f'row{i:02}'
    d=denom(row)
    text=f'def {nm} : RawRow := {showrow(row,d)}\n'
    text+=f'theorem {nm}_length : {nm}.terms.length={i} := by decide +kernel\n'
    text+=f'theorem {nm}_positive : 0<{nm}.den := by decide +kernel\n'
    text+=f'theorem {nm}_clock : {nm}.summed.eqCheck (clk (cid {i}))=true := by decide +kernel\n'
    (P/f'Row{i:02}.lean').write_text(block(text,['ClockData']))
stmt='def row : Nat→RawRow\n'+''.join(f'  | {i} => row{i:02}\n'for i in range(n))+'  | _ => ⟨[],1⟩\n'
split='  have hcase : '+' ∨ '.join(f'i={i}'for i in range(n))+' := by omega\n'
split+='  rcases hcase with '+'|'.join('rfl'for _ in range(n))+'\n'
for suff,st in [('length','(row i).terms.length=i'),('positive','0<(row i).den'),('clock','(row i).summed.eqCheck (clk (cid i))=true')]:
    stmt+=f'theorem row_{suff} (i : Nat) (h : i<21) : {st} := by\n'+split
    stmt+=''.join(f'  · exact row{i:02}_{suff}\n'for i in range(n))
(P/'Rows.lean').write_text(block(stmt,[f'Row{i:02}'for i in range(n)]))
dd=denom(b+T)
r=f'def weights : RawRow := {showrow(b,dd)}\n'
r+='def selected (k : Nat) := (List.zip code weights.terms).filterMap (fun (j,p)=>if j=k then some p else none)\n'
r+='def group (k : Nat) : Reading := ⟨sumPair (selected k), weights.den⟩\n'
r+='def commonDen : Int := weights.den\n'
r+='theorem weightsPos : 0<weights.den := by decide +kernel\n'
r+='theorem weightsLength : weights.terms.length=21 := by decide +kernel\n'
r+='theorem totalOne : weights.summed.eqCheck ⟨([1],[]),1⟩=true := by decide +kernel\n'
r+='theorem nontopZero : (group 1).eqCheck ⟨zpair,1⟩=true ∧ (group 2).eqCheck ⟨zpair,1⟩=true ∧ (group 3).eqCheck ⟨zpair,1⟩=true := by decide +kernel\n'
r+='theorem symmetricGroups : (group 0).eqCheck (group 4)=true ∧ (group 5).eqCheck (group 6)=true ∧ (group 7).eqCheck (group 8)=true ∧ (group 9).eqCheck (group 10)=true := by decide +kernel\n'
for j,k in enumerate((0,5,7,9)):
    r+=f'def pairMass{j} : Reading := {showread(T[k],dd)}\n'
    r+=f'theorem pairMass{j}_ok : (group {k}).eqCheck pairMass{j}=true := by decide +kernel\n'
(P/'Weights.lean').write_text(block(r,['ClockData']))
print('literal clock codes',clk)
