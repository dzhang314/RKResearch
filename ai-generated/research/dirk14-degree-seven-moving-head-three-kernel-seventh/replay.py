"""Two certified real triple-matched seventh reverse rows."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
from sympy import Poly

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    old=run_path(str(root/"dirk14-degree-seven-origin-paid-old-bank/replay.py"))
    head=run_path(str(root/"dirk14-degree-six-moving-grade-eight-sixth/replay.py"))
a,w,v,h,ts=head["t"],head["w"],head["v"],head["h"],head["m"]
Q,O,I,add,sc,ev,mul,J,hull,d=(old[k]for k in ("Q","O","I","add","sc","ev","mul","J","hull","d"))
oldbasis=old["basis"]
zero=O

def poly3(f):
    return [(k,Q(t)) for k,t in Poly(f,w,v,h).terms()]
def evaluate(p,b):
    return sum((a*b[0]**k*b[1]**j*b[2]**l for (k,j,l),a in p),O)
def calc(f,params):
    return evaluate(poly3(f),params[1:])
full=[]
for p in oldbasis:
    full.append([((k-1,*exps),p[k]*a) for k,r in enumerate(head["Rmod"],1) for exps,a in poly3(r)])
full.append([((0,*exps),a)for exps,a in poly3(head["res"])])
deg=[max(k[i]for p in full for k,a in p)+1 for i in range(4)]
Jfull=[[[(tuple(t-int(j==i) for j,t in enumerate(k)),a*k[i]) for k,a in p if k[i]]
        for i in range(4)] for p in full]
def evaluator(bs):
    powers=[[f**k for k in range(n)]for f,n in zip(bs,deg)]
    def eval(p):
        return sum((a*powers[0][i]*powers[1][j]*powers[2][k]*powers[3][l] for (i,j,k,l),a in p),O)
    return eval
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),O)

raw=[
("""0.476681542215181415252208159056989508201005300161474420125 0.440194538174373269307994790324733877983386152761408778313 0.260254800344144082922677421651836344428374795201724159669 0.00261113939730534008596539050130461267365339953553091024399""",
 """-194167.9534472717683430176104093543536287801611 237179.54487361616081600316188703431389678538544 -103647.55812911355933651308937192736324200737579 -30.010245386299059397839218729410907743887580913
1003761.982326393720263948618227742914051587335 -1000190.7801818813167637636976399996263234026102 366455.46782625636044127782843067367877031580478 870.86114985980408488624468738900787034681471473
251400.17856891722673299114236124597877558133319 -277209.02497487568658932866258719375989582384282 109161.7296060395922439296391985350712602273917 479.71299309776601084214008871239311029434050565
8321.6239436901089613316202350979313759105506461 -9175.925302716265154502254304100686897316768592 3613.3739760857838948496826948268150204713873395 12.115242285181489991291809745736003840665660756"""),
("""0.0788632099665246756499448017166465887420190556159263432673 1.21446256048305098989215019867079282918751732867743507248 1.36151173810687455438703861720902096967367833816420491988 0.232561197666647029528442889777095560360759064429051919061""",
 """4209337515.2616768594582324969317965507716490977 -5948659045.1342420536028978587206436893296199196 2851446075.6960207421382277424024707180181494845 -4497.648391302870927445488565853674137693325291
-29810987215.397179934158187342678777579534816414 33136276196.294240019188698409200459147694136503 -13396179607.215927231887145919099399984512386598 -31110.402475781550346910864644427005505543623138
-58817754114.864634332083152344779964500791631813 75910452514.630815864309153357599620619048622909 -33986559015.882808835505638508875554766816368367 -176114.85434863702222933231368521884086510677398
148859491.5634897460144692465015317814326179996 -192118715.44116983644579529433855976690234307873 86015217.194739310797226242960672047178504209342 477.46704199104758885368441806006289364806117837""")]
# Preconditioners are fixed exact decimal numbers. Slight rounding of them
# is immaterial, as it is checked against the original derivative.
radius=Q("1e-23")
fixtures=[]
pA=[[Q(ts["F"].to_sympy(u)) for u in r[:5]] for r in ts["A"][:5]]
baseX=list(map(Q,head["xs"]))
baseH=list(map(Q,head["hs"]))
T=[0,0,1,ts["T3"],ts["T4"],ts["T5"]]
R=head["R"]
def pol(p):
    P=Poly(p,a)
    return [O] if P.is_zero else [Q(P.nth(j)) for j in range(P.degree()+1)]
T,R=list(map(pol,T)),list(map(pol,R))
qk=list(map(pol,head["Qmod"]))
for center,PP in raw:
    center=list(map(Q,center.split()))
    P=[list(map(Q,line.split())) for line in PP.splitlines()]
    box=[(u-radius).union(u+radius) for u in center]
    fv=list(map(evaluator(center),full))
    area=evaluator(box)
    j=[[area(p)for p in row]for row in Jfull]
    defects=[[I*int(i==k)-dot(P[i],row) for k,row in enumerate(zip(*j))] for i in range(4)]
    assert all(abs(dot(row,fv))<Q("1e-32") for row in P)
    assert all(sum(map(abs,row),O)<Q("1e-4") for row in defects)
    eta,w7,v6,h6=box
    vals={k:calc(head[k],box) for k in ("c","U","V","f2","Delta","Hnum","Unum0")}
    delta=calc(head["ell"][0],box)
    en=calc(head["E"][0],box)
    lc=calc(head["q"].LC(),box)
    assert all(b.is_finite() and 0 not in b for b in list(vals.values())+[delta,h6,lc,en,eta])
    d6=-en/delta
    u6=vals["U"]/delta
    mu=vals["V"]/vals["U"]
    h7=vals["Hnum"]/vals["Delta"]
    u7=vals["U"]*vals["Unum0"]/vals["Delta"]
    assert all(abs(u)>Q(".001") for u in (h6,h7,u6,u7))
    X=baseX+[v6,w7]
    H=baseH+[h6,h7]
    U=[O]*5+[u6,u7]
    new=[eta*u for u in X]
    assert all(abs(u-v)>Q(".010") for i,u in enumerate(new) for v in new[:i])
    assert all(abs(u-v)>Q(".010") for u in new for v in old["sites"])

    def card(xs):
        return [sc(q,1/ev(q,x)) for i,x in enumerate(xs)
                for q in [hull(xs[:i]+xs[i+1:])]]
    def prim(p,x):
        return ev(J(p),x)
    def pk(p,T,x):
        return sum((u*ev(t,x)for u,t in zip(p,T)),O)
    row6=[prim(p,v6)+h6*pk(p,T,v6)-d6*ev(p,v6) for p in card(X[:5])]+[d6]
    row7=[prim(p,w7)+h7*pk(p,T,w7)+u7*p[5] for p in card(X[:6])]+[O]
    A=[r+[O,O] for r in pA]+[row6+[O],row7]
    assert all(A[i][j]==O for i in range(7) for j in range(i+1,7))
    for j,t in enumerate(T):
        inp=[x**j for x in X]
        assert all(0 in dot(row,inp)-x**(j+1)/(j+1)-h*ev(t,x)-(u if j==5 else O)
                   for row,x,h,u in zip(A,X,H,U))
    for j,t in enumerate(R):
        inp=[x**j*h for x,h in zip(X,H)]
        assert all(0 in dot(row,inp)-h*ev(t,x)-(mu*u if j==2 else O)
                   for row,x,h,u in zip(A,X,H,U))
    atom=[]
    for p in oldbasis:
        pc=[c*eta**j if j else O for j,c in enumerate(p)]
        qq=[sum((pc[j]*qk[j-1][i] for j in range(1,7) if i<len(qk[j-1])),O) for i in range(4)]
        al=-(ev(pc,v6)+h6*ev(qq,v6))/u6
        assert all(0 in ev(pc,x)+h*ev(qq,x)+al*u for x,h,u in zip(X,H,U))
        atom.append((pc,qq,al))
    fixtures.append(dict(eta=eta,X=X,H=H,U=U,A=A,box=box,T=T,R=R,mu=mu,relations=atom))
assert len(fixtures)==2
print("Two strict real four-variable contractions for the true sixth and all three divided old kernel equations.")
print("Both literal seventh rows: all 63 original scalar/marked reads, 21 true old relation reads, both live surplus axes and strict physical separation.")
