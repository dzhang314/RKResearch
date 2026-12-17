#!/usr/bin/env python3
"""One Gauss-seven residue for both moving-knot uniform forward ingresses."""
import ast
from hashlib import sha256
from itertools import combinations, permutations
from math import isqrt, prod
from pathlib import Path
from sys import argv
from textwrap import dedent

assert __debug__ and len(argv) == 2
BASE = Path(argv[1])
P = 101533
ROOTS = [18761,42331,49697,50767,51837,59203,82773]
LEGENDRE = [-1,56,-756,4200,-11550,16632,-12012,3432]
assert all(P % i for i in range(2,isqrt(P)+1))

def pinned(name, digest):
    source = (BASE/name).read_bytes()
    assert sha256(source).hexdigest() == digest
    return source.decode()

def frag(source, start, end):
    assert source.count(start) == source.count(end) == 1, (start,end)
    return dedent(source[source.index(start):source.index(end)])

cache={}
def run(chunk, scope):
    if chunk not in cache:cache[chunk]=compile(chunk, "<pinned math fragment>", "exec")
    exec(cache[chunk], scope)

leading = pinned("dirk14-twelve-dead-leading-triple-replay.py",
                 "468c235962b4c24219032db80962e5e8e6e89bf44dc0962401d3d1c810c26b68")
bootstrap = leading.split("assert len(set(proper)|{0,1})==8",1)[0]
assert bootstrap.count("p=100279") == 1
assert bootstrap.count("proper=[26138,39768,49844,50436,60512,74142]") == 1
bootstrap = bootstrap.replace("p=100279",f"p={P}").replace(
    "proper=[26138,39768,49844,50436,60512,74142]",f"proper={ROOTS}")
M = {}
run(bootstrap,M)
assert len(set(ROOTS+[0,1])) == 9 and all(M["at"](LEGENDRE,t)==0 for t in ROOTS)
run(frag(leading,"def clean_fifth_norm(","for h,R in [*permutations(proper,2)"),M)
prefix = frag(leading,"        def actual_prefix(d):","        P=hull(uvw)\n")
model = frag(leading,"        def fourth_model(d,rows,target,x):",
             "        def typed_early(d,eta,before):")
three = frag(leading,"        for x in (() if proper_only else following):\n"
                      "            key=(u,v,w,x)\n",
             "        live_d={0:Laurent(),u:Laurent(pow(u,3,p)*I(6)),v:tv,w:zw}\n")
three = three.replace("for x in (() if proper_only else following):","for x in following:")
first4start="        live_d={0:Laurent(),u:Laurent(pow(u,3,p)*I(6)),v:tv,w:zw}\n"
first4 = frag(leading,first4start,
              "        for x,y in (tuple(following),tuple(reversed(following))):\n            zr,kr,dia0,dia1,a0,a1=fourth_model(live_d,live_rows,live_target,x)\n")
project = frag(leading,"            zr,kr,dia0,dia1,a0,a1=fourth_model(live_d,live_rows,live_target,x)\n",
               "            # The actual fifth live row has six physical inputs and no\n")
copies = frag(leading,"        for x in following:\n            seeded=uvw+[x]\n",
              "        for matched,mu in enumerate((u,v,w)):\n")

counts = [0]*5
copy_products = [1]*5
def copy_record(i, value, role):
    assert value, (i, role)
    copy_products[i] = copy_products[i]*value % P
    counts[i] += 1
L = M["Laurent"]
M.update(tv=L(1,(1,0)),zw=L(1,(0,1)),inactive_roles=set(),inactive_product=1,
         first_copy_roles=set(),first_copy_record=copy_record)

def gram_rank(rows):
    # Return a single scalar certificate even when the pivot minor varies.
    assert len(rows)==32 and all(len(row)==35 for row in rows)
    dot=M["dot"]
    gram=[[0]*32 for _ in rows]
    for i,row in enumerate(rows):
        for j in range(i+1):
            gram[i][j]=gram[j][i]=dot(row,rows[j])
    return M["det"](gram)
M["rectangular_minor"]=gram_rank

short2=prod(M["at"](M["J"](M["hull"]([0,u,v])),v)
            for u,v in permutations(ROOTS,2)) % P
short3=mark3=guards3=degree12=clean5=1
n12=n5=0
for u,v,w in permutations(ROOTS,3):
    uv,uvw=[0,u,v],[0,u,v,w]
    Qv,Qw,phi=M["card"](uv),M["card"](uvw),M["card"]([u,v,w])
    Xpoly=M["hull"](uvw); JP=M["J"](Xpoly)
    marks={t:M["at"](JP,t) for t in (u,v,w)}
    assert all(marks.values())
    short3=short3*marks[w]%P
    mark3=mark3*prod(marks.values())%P
    M.update(u=u,v=v,w=w,uv=uv,uvw=uvw,Qv=Qv,Qw=Qw,phi=phi,P=Xpoly,JP=JP,marks=marks,
             following=[t for t in ROOTS if t not in (u,v,w)])
    for block in (prefix,model,three,first4):
        run(block,M)
    f0,f1,f2=M["F"]
    guards3=guards3*f0[1]*f0[2]*f1[0]*f1[2]*f2[0]*f2[1]%P
    for x in M["following"]:
        M["x"]=x
        run(project,M)
        N=M["N"]
        degree12=degree12*N[-1]*N[0]%P
        n12+=1
        X=uvw+[x]
        polys=M["card"](X)
        dl=[[M["live_d"][t]] for t in uvw]+[[L(),L(1)]]
        for y in M["following"]:
            if y==x: continue
            unit=M["clean_fifth_norm"](M["F"],M["Nu"],M["q0"],M["q1"],X,polys,dl,y)
            assert unit,(u,v,w,x,y)
            clean5=clean5*unit%P
            n5+=1
    run(copies,M)
assert (len(M["inactive_roles"]),n12,n5,counts)==(840,840,2520,[840]*5)
assert [short2,short3,mark3,guards3,M["inactive_product"],degree12,clean5]==[
    42317,81654,56336,86060,93685,41549,69316]
assert copy_products==[80131,77066,83636,83765,8682]
print('moving uniform, short/new/first-copy:',P,ROOTS,[42,210,840,840,2520],
      [short2,short3,mark3,guards3,M["inactive_product"],degree12,clean5],copy_products)

external=pinned("dirk14-external-clock-replay.py",
    "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d")
repeat=pinned("dirk14-six-proper-current-repeat-replay.py",
    "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567")
uniform=pinned("dirk14-seven-shared-both-six-replay.py",
    "fb388e66425998037e2b289baee27f0ae2ca8d9a55bf4e44898195a26a7775b8")
E=dict(p=P,permutations=permutations,prod=prod,isqrt=isqrt)
helpers=frag(external,"def helpers(p,roots):","def check_seven(p,R):")
assert helpers.count("D6=[1,-27,225,-825,1485,-1287,429]")==1
assert helpers.count("len(set(roots+[0,1]))==8")==1
helpers=helpers.replace("D6=[1,-27,225,-825,1485,-1287,429]",f"D6={LEGENDRE}").replace(
                        "len(set(roots+[0,1]))==8","len(set(roots+[0,1]))==9")
run(helpers,E)
br=next(n for n in ast.parse(external).body if isinstance(n,ast.FunctionDef)
        and n.name=="binary_resultant")
run(ast.get_source_segment(external,br),E)
inv,hull,ev,card,J,det,*_=E["helpers"](P,ROOTS)
E.update(inv=inv,hull=hull,ev=ev,card=card,J=J,det=det,
         res=E["binary_resultant"],S=ROOTS,zero_triples=set(),
         zero_two=[1]*5,zero_three=[1]*4)
run(frag(repeat,"def _shared_actual_four(p,S,inv,ev,card):",
         "# Shared physical-ten fourth comparison"),E)
run(frag(repeat,"        class B:\n","        def profile(r,s,w,x,y):"),E)
start=repeat.index("        def profile(r,s,w,x,y):")
rblock=repeat[start:repeat.index('        fwd=[1-z for z in S]\n',start)]
run(frag(rblock,"        def trim(F):\n","        def qr(F,G):"),E)
run(frag(rblock,"        def record(A,B):\n","        interp=[card(range(17),u) for u in range(17)]"),E)
E["sc"]=lambda value,poly:E["trim"]([value*z%P for z in poly])
E["actual_four"],_,_=E["_shared_actual_four"](P,ROOTS,inv,ev,card)
probe=next(ast.literal_eval(n.value) for n in ast.parse(uniform).body
           if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="probe" for t in n.targets))
probe=frag(probe,"                if X[:3] not in zero_triples:\n",
                "                if X[:4] not in zero_quads:\n")
for r,s,w in permutations(ROOTS,3):
    E.update(r=r,s=s,w=w,x=next(u for u in ROOTS if u not in (r,s,w)),
             X=(r,s,w),c=r**3*inv(6)%P)
    run(probe,E)
assert len(E["zero_triples"])==210
assert E["zero_two"]==[33919,33919,81654,82354,89837]
assert E["zero_three"]==[44451,63149,42483,80131]
print('moving uniform, numerical-zero after two/three:',P,[210,210],
      E["zero_two"],E["zero_three"])

def cubic(knots):
    a,b,c=knots
    s1,s2,s3=a+b+c,a*b+a*c+b*c,a*b*c
    return (s1*s2*s2-9*s1*s1*s3+18*s2*s3)%P
triples=[list(combinations(U,3)) for U in (ROOTS,[(1-u)%P for u in ROOTS])]
assert [len(T) for T in triples]==[35,35]
cubic_products=[prod(map(cubic,T))%P for T in triples]
assert cubic_products==[85155,85155]
print('moving three-passive cubic, forward and reflected:',P,[35,35],cubic_products)

# The actual one-axis typed scalar solver, on the same moving family.
M["live_labels"]=ROOTS
run(frag(leading,"def crossing_response(M,b):","cross_counts=[0,0]"),M)
run(frag(leading,"def typed_scalar(x,slots,corrections):","assert typed_counts=="),M)
assert M["typed_counts"]==[42,252,210,210,840]
assert M["typed_products"]==[52519,99877,89870,22915]
assert M["typed_last_det"]==25932 and M["typed_last"]==[9327,9327,41598]
print('moving one-axis typed scalar:',P,M["typed_counts"],M["typed_products"],
      M["typed_last_det"],M["typed_last"])

# Four passive reads with two genuine fourth axes; allow a zero exception.
def named_helper(source, name):
    fn, = (n for n in ast.parse(source).body
           if isinstance(n, ast.FunctionDef) and n.name == name)
    return ast.get_source_segment(source, fn)

run(named_helper(external,"binary_ops"),E)
E["_dirk14_external_shared"]=lambda:E
four=named_helper(repeat,"_dirk14_four_passive_reads")
selector="for tau in (x for x in proper if x not in R):"
assert four.count(selector)==1
# At this split the reflected moving knots give the same numerical tuples.
assert sorted((1-x)%P for x in ROOTS)==ROOTS
four=four.replace(selector,"for tau in (x for x in [0,1,*proper] if x not in R):")
for before,after in (
    ("late, early = [], []","late, early, unit_raw = [], [], []"),
    ("early.append(","(unit_raw if tau==1 else early).append("),
    ("for rows in (late,early)]","for rows in (late,early,unit_raw)]"),
):
    assert four.count(before)==1
    four=four.replace(before,after)
run(four,E)
zero,one,unit_raw=E["_dirk14_four_passive_reads"](P,ROOTS)
assert zero==(140,[26424,13353,98342,47175])
assert one==(560,[41494,15458,3380,91754,17729])
assert unit_raw==(140,[13353,81797,57644,45539,53000])

two_count,two_unit,kr=0,1,1
unit_two_count,unit_two_product=0,1
for R in combinations(ROOTS,4):
    K=hull([0,*R])
    a={x:J(K,x) for x in R}
    assert all(a.values())
    kr=kr*prod(a.values())%P
    outside=[x for x in ROOTS if x not in R]
    pairs=[*combinations([0,*outside],2),*((1,x) for x in outside)]
    for last in R:
        T=[x for x in R if x!=last]
        H=hull([0,*T])
        for tau,rho in pairs:
            u=sum((x-tau)*(x-rho)*J(H,x)*inv(a[x]*prod(x-y for y in T if x!=y))
                  for x in T)%P
            assert u,(R,T,tau,rho)
            if tau==1:
                unit_two_count+=1
                unit_two_product=unit_two_product*u%P
            else:
                two_count+=1
                two_unit=two_unit*u%P
assert (two_count,two_unit,kr)==(840,21782,20920)
assert (unit_two_count,unit_two_product)==(420,23247)
print("moving four-passive with true fourth axes:",P,zero,one,(two_count,two_unit),kr)

# The fifth-only second axis needs the other genuine fourth refunds.
run(named_helper(repeat,"_one_active_simplex_rank"),E)
refund=named_helper(repeat,"_one_active_fifth_refunds")
skip="        if p != 100279:\n            continue\n"
assert refund.count(skip)==1
run(refund.replace(skip,""),E)
fifth=E["_one_active_fifth_refunds"](P,ROOTS,(inv,hull,ev,card,J,det),
                                    E["binary_ops"](P),E["binary_resultant"])
assert fifth==[(35,[91593,52542,50444]),(210,[99815,28138,32155]),
               (1680,[46362,93633,8662])]

# With two actual exceptions their labels are 0 and the fifth-only axis t.
def third_weight(T, x):
    return inv(prod(x-y for y in T if y!=x))

counts,units,guards=[0]*3,[1]*3,[1]*4
def fifth_pay(i, value, role):
    value%=P
    assert value,(i,role)
    counts[i]+=1
    units[i]=units[i]*value%P

for R in combinations(ROOTS,4):
    K=hull([0,*R])
    A={x:J(K,x) for x in R}
    assert all(A.values())
    guards[0]=guards[0]*prod(A.values())%P
    for t in (t for t in ROOTS if t not in R):
        r={x:x*(x-t)*inv(A[x])%P for x in R}
        assert all(r.values())
        guards[1]=guards[1]*prod(r.values())%P
        h={x:inv(r[x]) for x in R}
        for x,y in combinations(R,2):
            Q=hull([0,x,y])
            a,b=J(Q,x),J(Q,y)
            assert a and b
            guards[2]=guards[2]*a*b%P
            fifth_pay(0,a*r[x]-b*r[y],(R,t,x,y))
        for last in R:
            T=[x for x in R if x!=last]
            H=hull([0,*T])
            W={x:third_weight(T,x) for x in T}
            for nu in (0,t):
                fifth_pay(2,sum((x-nu)*J(H,x)*W[x]*inv(A[x]) for x in T),(R,T,t,nu))
            cards={x:card([0,*T,t],x) for x in [*T,t]}
            for x in T:
                Q=hull([0,x,t])
                a,b=J(Q,t),J(Q,x)
                assert a and b
                guards[3]=guards[3]*a*b%P
                vals={**h,t:a*inv(b)*h[x]%P}
                fit=[sum(vals[y]*cards[y][j] for y in cards)%P for j in range(5)]
                fifth_pay(1,sum(W[y]*r[y]*J(fit,y) for y in T),(R,T,t,x))
assert (counts,units,guards)==([630,1260,840],[42367,74592,78375],[20920,25630,72173,95963])
print("moving fifth-only refunds:",P,fifth,counts,units,guards)
print("moving reflected two-fourth axes, exceptional unit:",P,unit_raw,(unit_two_count,unit_two_product))

# A reflected zero-seed cubic axis may be the exterior numerical unit.
from textwrap import indent

axis=named_helper(leading,"reverse_four_axis_seed_guards")
w_marker="        # Seed zero at w:"
x_marker="        # Seed zero at x:"
end_marker="    assert counts==[3360,3360]"
assert all(axis.count(k)==1 for k in (w_marker,x_marker,end_marker))
lead,third=axis.split(w_marker)
third,fourth=third.split(x_marker)
fourth,_=fourth.split(end_marker)
old_label="    labels=[1]+proper"
old_loop="    for u,v,w,x in permutations(labels,4):"
assert lead.count(old_label)==lead.count(old_loop)==1
lead=lead.replace(old_label,"    labels=proper").replace(
    old_loop,"    for u,v,w,x in permutations([1,*labels],4):\n"
             "        if u==1 or v==1:\n            continue")
run(lead+"        if x!=1:\n"+indent(w_marker+third,"    ")+
         "        if w!=1:\n"+indent(x_marker+fourth,"    ")+
         "    return counts,products\n",M)
axis_counts,axis_products=M["reverse_four_axis_seed_guards"]()
assert axis_counts==[4200,4200] and axis_products==[55687,97187]
print("moving reflected four, zero-seed third/fourth:",P,axis_counts,axis_products)

# Reflected fifth-only second axis: genuinely all fixed raw-unit/moving roles.
rfsource=pinned("dirk14-single-support-fourth-refund-replay.py",
                "1673fc97470c2de3cbd7ddffa54d8a1cc3f35b887a06d3352fc7532730818c7e")
old_pair="combinations([0,*[x for x in S if x not in R]],2)"
old_mask="                    for sigma in pair:"
rffrom="def weight(T,x):"
rfto="assert (counts,products,guards)"
assert all(rfsource.count(k)==1 for k in (old_pair,old_mask,rffrom,rfto))
rfsource=rfsource[rfsource.index(rffrom):rfsource.index(rfto)]
rfsource=rfsource.replace(old_pair,"combinations([1,*[x for x in S if x not in R]],2)")
rfsource=rfsource.replace(old_mask,"                    for sigma in (pair if t==last else ()):")
RF=dict(p=P,S=ROOTS,inv=inv,hull=hull,card=card,J=J,prod=prod,combinations=combinations)
run(rfsource,RF)
rfout=(RF["counts"],RF["products"],RF["guards"])
assert rfout==([1260,10080,5040],[40340,78593,6063],[20920,76590,95963,17225])

rfcount,rfunits=0,1
for R in combinations(ROOTS,4):
    KR=hull([0,*R])
    for last in R:
        T=[x for x in R if x!=last]
        KT=hull([0,*T])
        for nu in (1,*[x for x in ROOTS if x not in R]):
            u=sum((x-nu)*J(KT,x)*third_weight(T,x)*inv(J(KR,x)) for x in T)%P
            assert u,(R,T,nu)
            rfcount+=1
            rfunits=rfunits*u%P
assert (rfcount,rfunits)==(560,66752)
print("moving reflected fifth-only refunds:",P,*rfout,(rfcount,rfunits))
