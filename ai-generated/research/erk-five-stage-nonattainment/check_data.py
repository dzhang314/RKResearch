"""Independent exact replay of the Lean polynomial data and confluent limits."""
from fractions import Fraction as Q
from pathlib import Path
import ast,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"erk-five-fifteen-conditions"))
from family import construct
p=HERE.parent.parent/"lean/RKCert/ReviewedNative/ConfluentFive.lean"
s=p.read_text()
def literal(name,next_name):
 return s.split("def "+name+" :",1)[1].split(" := ",1)[1].split(next_name,1)[0].strip()
d=ast.literal_eval(literal("d","def e"))
e=ast.literal_eval(literal("e","def M"))
M=ast.literal_eval("[["+literal("M","def w")[3:-1].replace(";", "],[")+"]]")
w=ast.literal_eval(literal("w","def target")[1:])
def val(p,x):
 y=Q(0)
 for c in reversed(p):y=y*x+c
 return y
def coeff(p,k):return p[k] if k<len(p) else 0
assert d[0]==-720 and e[:2]==[0,-216]
assert Q(w[0][1],e[1])==Q(1,8) and Q(w[2][1],e[1])==Q(125,216)
assert w[3][0]+w[4][0]==0 and Q(w[3][1]+w[4][1],e[1])==Q(8,27)
assert Q(w[4][0],e[1])==-Q(1,36)
assert [Q(coeff(p,0),d[0])for p in M[3]]==[1,-Q(15,4),Q(15,4),0,0]
assert [coeff(p,0)for p in M[3]]==[coeff(p,0)for p in M[4]]
assert [Q(coeff(v,1)-coeff(u,1),d[0])for u,v in zip(M[3],M[4])]==[Q(33,4),-Q(135,4),Q(55,2),-1,0]
# The first capped path has a finite limit: its last edge vanishes.
assert coeff(M[4][3],0)==0
# The other two capped paths have leading poles differing by the first clock.
assert abs(Q(w[3][0],e[1])*Q(M[3][2][0],d[0])*Q(M[2][1][0],d[0]))==Q(1,32)
assert abs(Q(M[1][0][0],d[0]))<1
count=0
for k in range(4,41):
 x=Q(1,2**k)
 A,b=construct((2-x)/5)
 assert [[val(p,x)/val(d,x)for p in row]for row in M]==A
 assert [val(p,x)/val(e,x)for p in w]==b
 W=max(Q(1),abs(b[4]*A[4][3]*A[3][2]*A[2][1]),
       abs(b[3]*A[3][2]*A[2][1]),abs(b[3]*A[3][2]*A[2][1]*A[1][0]))
 assert x*W>=Q(1,67440)
 count+=1
print(f"{count} exact dyadic tableaux agree with the Lean polynomial data; confluent coefficient and three-path amplification limits verified.")
