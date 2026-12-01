"""Exact unsplit fourth vertical reverse row and signed quartic attachment."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parent.parent
pre=run_path(str(base/"dirk14-degree-six-vertical-d1-repeat-three-rows"/"replay.py"))
add,division,divided_integral,dot,ev,hull,moment,mul,scale,solve=(
    pre[k] for k in ("add","division","divided_integral","dot","ev","hull","moment","mul","scale","solve"))
I,O,Q,B,C,Q2,out=(pre[k] for k in ("I","O","Q","B","C","Q2","out"))
run_path(str(Path(__file__).with_name("symbolic.py")))

c,g,h,A=(pre[k][:] for k in ("c","g","h","A"))
y,x=c[:2]
r=x/y
ph=[[u,v,v*t] for u,v,t in zip(g,h,c)]
cub=[dot(row,[v**3 for v in c])-t**4/4 for row,t in zip(A,c)]
T3,_=solve(ph,cub,lambda v:v!=0)
R0,_=solve(ph,[dot(row,h) for row in A],lambda v:v!=0)
z=-2*y*r*(r+1)/(r*r-6*r+1)
assert z==F(25553,401930)
q=T3[1]+T3[2]*z-x-y-z
assert q!=0
hz=-sum(v*z**(j+1)/(j+1) for j,v in enumerate(hull([y,x,z])))/q
assert hz==F(152998427319818509,19479263120717100000)
split=dot(A[1],g)/h[1]
c+=[z]; g+=[F(0)]; h+=[hz]
row,pivot=solve([[F(1)]*4,c,[t*t for t in c],g],
                [z,z*z/2,z**3/3+hz,split*hz],lambda u:u!=0)
assert all(pivot) and row[-1]==0 and row[0]!=0 and row[2]!=0
assert dot(row,[v**3 for v in c])-z**4/4==hz*(T3[1]+T3[2]*z)
assert dot(row,h)==hz*(R0[1]+R0[2]*z)
A=[u+[F(0)] for u in A]+[row]
print("Unsplit original fourth row (both physical y taps live) pays actual D3 and Ahat(h), with exact zero self.")

# Reattach the three distinct paid heights on six spare numerical sites.
nodes=list(map(Q,(y,x,z)))
heights=list(map(Q,((h[0]+h[2])/2,h[1],h[3])))
fixed=nodes+list(map(Q,("-.86",".29")))
B5=mul(B,hull(fixed))
def gap(om):
    return division(add(mul(om,C),scale(divided_integral(om,[I]),-1)),Q2)[1]

mod=[gap([O]*j+B5) for j in range(5)]
mat,rhs=[],[]
for i,(t,amp) in enumerate(zip(nodes,heights)):
    p=mul(B,hull(fixed[:i]+fixed[i+1:]))
    mat.append([moment(p,j) for j in range(4)]+[-ev(Q2,t)/amp])
    rhs.append(-moment(p,4))
for j in range(2):
    mat.append([u[j] for u in mod[:4]]+[O])
    rhs.append(-mod[4][j])
s,piv=solve(mat,rhs,lambda u:0 not in u)
assert all(abs(u)>Q("1e-10") for u in piv)
P,lam=s[:4]+[I],s[4]
assert -Q("1.32e-5")<lam<-Q("1.31e-5")
roots=[]
for lo,hi in (("-1.311225833298","-1.311225833297"),
              ("-.346658793307","-.346658793306"),
              (".625666790715",".625666790716"),
              (".880078779877",".880078779878")):
    l,u=map(Q,(lo,hi))
    assert ev(P,l)*ev(P,u)<O
    roots.append(l.union(u))
sites=out["sites"]+fixed+roots
assert len(sites)==14
assert all(abs(t-u)>Q(".099") for i,t in enumerate(sites) for u in sites[:i])
assert all(abs(ev(Q2,t))>Q(".055") for t in sites)
Om=mul(B5,P)
dOm=[j*v for j,v in enumerate(Om) if j]
num=[moment(division(Om,[-t,I])[0]) for t in sites]
w=[m/ev(dOm,t) for m,t in zip(num,sites)]
assert all(Q("1.6e-9")<abs(v)<Q(".32") for v in w)
assert Q("8e-10")<abs(w[5]/2)
for t,j,amp in zip(nodes,range(5,8),heights):
    assert 0 in amp*num[j]-lam*ev(Q2,t)
print("Five affine pivots, four real simple roots, all fourteen actual scalar masses live and both pair shares preserved.")

def Aread(v):
    return [dot(a,v) for a in A]

ph=[[u,v,v*t,v*t*t] for u,v,t in zip(g,h,c)]
for j in range(6):
    data=[t**j for t in c]
    res=[u-t**(j+1)/(j+1) for u,t in zip(Aread(data),c)]
    if j<=2:
        assert res==([F(0)]*4,g,h)[j]
    else:
        cols=min(j,4)
        test=[row[:cols] for row in ph]
        rows=[0,1,2,3][:cols]
        coeff,_=solve([test[j] for j in rows],[res[j] for j in rows],lambda q:q!=0)
        assert [dot(row,coeff) for row in test]==res
scoef=y-split*h[0]/g[0]
assert Aread(g)==[scoef*u+split*v for u,v in zip(g,h)]
for j in range(3):
    data=[v*t**j for v,t in zip(h,c)]
    res=Aread(data)
    cols=min(j+3,4)
    test=[row[:cols] for row in ph]
    coeff,_=solve(test[:cols],res[:cols],lambda q:q!=0)
    assert [dot(row,coeff) for row in test]==res
print("All forty original scalar/marked reads pass exactly on the four distinct physical reverse rows, with the repeated label retained.")
