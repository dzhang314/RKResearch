"""One oriented g=1 section; standard-library exact arithmetic, no Lean build."""
import argparse
import ast
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
import json
from math import factorial, prod
from pathlib import Path
import subprocess
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent
REV="eba7e9127ad793ecb6f0842c272eb0b158bf40ba"
RESEARCH="ai-generated/research/sdirk-eight-depth-nine-"
LEAN="ai-generated/lean/RKCert/ReviewedNative"
P,U,G=1031,559,1

class F:
    """Canonical dense F_p[V] coefficient vector, increasing powers."""
    def __init__(self,a=0):
        if isinstance(a,F):
            self.c=a.c
            return
        a=[a] if isinstance(a,int) else a
        c=[x%P for x in a]
        while c and not c[-1]:
            c.pop()
        self.c=tuple(c)
    def __eq__(self,o):
        return self.c==F(o).c
    def __add__(self,o):
        o=F(o)
        z=[0]*max(len(self.c),len(o.c))
        for i,a in enumerate(self.c): z[i]+=a
        for i,b in enumerate(o.c): z[i]+=b
        return F(z)
    __radd__=__add__
    def __neg__(self):
        return F(-a for a in self.c)
    def __sub__(self,o):
        return self+-F(o)
    def __rsub__(self,o):
        return F(o)+-self
    def __mul__(self,o):
        o=F(o)
        if not self.c or not o.c:
            return F()
        z=[0]*(len(self.c)+len(o.c)-1)
        for i,a in enumerate(self.c):
            if a:
                for j,b in enumerate(o.c):
                    z[i+j]+=a*b
        return F(z)
    __rmul__=__mul__
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        y,a=F(1),self
        while n:
            if n&1: y=y*a
            n>>=1
            if n: a=a*a
        return y
    def __divmod__(self,o):
        o=F(o)
        assert o.c, "polynomial division by zero"
        r=list(self.c)
        q=[0]*max(0,len(r)-len(o.c)+1)
        inv=pow(o.c[-1],-1,P)
        while len(r)>=len(o.c):
            i=len(r)-len(o.c)
            s=r[-1]*inv%P
            q[i]=s
            for j,a in enumerate(o.c):
                r[i+j]=(r[i+j]-s*a)%P
            while r and not r[-1]:
                r.pop()
        return F(q),F(r)
    def __floordiv__(self,o):
        q,r=divmod(self,o)
        assert r==0 and self==q*o, "non-exact polynomial quotient"
        return q

V=F([0,1])

def horner(x,cs):
    r=F(0)
    for a in reversed(cs): r=a+x*r
    return r

def xgcd(a,b):
    x,y,s,t=F(1),F(0),F(0),F(1)
    while b!=0:
        q,r=divmod(a,b)
        a,b,x,y,s,t=b,r,s,t,x-q*s,y-q*t
    d=pow(a.c[-1],-1,P)
    return d*a,d*x,d*y

def det(m):
    a,b,c=m
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def legacy(namespace,path,names,env):
    """Run only whitelisted, self-contained arithmetic function bodies."""
    p=ast.parse(namespace(path),filename=path)
    nodes=[n for n in p.body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in nodes}==set(names)
    assert all(not n.decorator_list for n in nodes)
    env["__builtins__"]={"enumerate":enumerate,"int":int,"len":len,
        "list":list,"map":map,"max":max,"pow":pow,"range":range,"sum":sum,"zip":zip}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),path,"exec"),env)
    return SimpleNamespace(**{n:env[n] for n in names})

def legacy_section(blob):
    o=legacy(blob,RESEARCH+"no-vertical-ends/pencil.py",
             ["head","N","C","mark","P3","pairs","integral"],{"factorial":factorial})
    a=legacy(blob,RESEARCH+"first-ratios-algebraically-dependent/algebra.py",
             ["det","raw","core"],{"o":o,"prod":prod,"permutations":permutations})
    a.o=o
    i=legacy(blob,RESEARCH+"source-previous-186-all-ranks-impossible/incidence.py",
             ["add","sc","src_checks"],{"s":a,"o":o})
    s,ms,clocks,rows=i.src_checks(P,G,U,V)
    return a.core(G,U,V)[0],s,ms,clocks,rows

def flow(w):
    # Functional j↦40320/(j+1)!; the leftmost slot acts last in
    # this bottom-up table, exactly as in IntegralWord.flow.
    z=[F(40320//factorial(j+1)) for j in range(len(w)+1)]
    for mark in reversed(w):
        if mark is None:
            z=[z[j+1]-G*z[j] for j in range(len(z)-1)]
        else:
            x,d=mark
            z=[(j+1)*d*z[j+1]-x*z[j] for j in range(len(z)-1)]
    return z[0]

BETA=1+2*V-V*V
FEED=4*V-BETA*(2-V)

def signed(w):
    return -2*(3*V-2)*flow(w+((1-G-G*V,1),None))-2*FEED*flow(w+(None,None))

def balanced(w):
    return 2*(3*U-2)*signed((None,(G*(1+U),1))+w)-2*(4*U-(1+2*U-U*U)*(2-U))*signed((None,None)+w)

@lru_cache(None)
def cells(slot):
    slots=((None,),((0,1),),())
    r=[[balanced(f+slot+a) for f in slots] for a in slots]
    return [r[0],[b-a for a,b in zip(r[1],r[2])],r[2]]

def shifted(m,p,q):
    a,h=p
    d,k=q
    return [[m[0][0],h*m[0][1]-a*m[0][2]],
            [k*m[1][0]-d*m[2][0],h*k*m[1][1]-a*k*m[1][2]-h*d*m[2][1]+a*d*m[2][2]]]

def four_minors():
    def forms(a,d):
        b,k,t=[shifted(cells(w),(a,1),(d,1)) for w in ((),((0,1),),(None,))]
        def mixed(m):
            return m[0][0]*t[1][1]+t[0][0]*m[1][1]-m[0][1]*t[1][0]-t[0][1]*m[1][0]
        return t[0][0]*t[1][1]-t[0][1]*t[1][0],mixed(b),mixed(k)
    mat=[]
    for x,y,z,w in zip(forms(0,0),forms(1,0),forms(0,1),forms(1,1)):
        mat.append([x,y-x,z-x,w-y-z+x])
    return [(-1)**k*det([r[:k]+r[k+1:] for r in mat]) for k in range(4)]

def native_incidences(q):
    def table(w):
        return shifted(cells(w),(q[1],q[0]),(q[2],q[0]))
    b,k,t=map(table,((),((0,1),),(None,)))
    def row(a): return t[0][0]*a[1][0]-t[1][0]*a[0][0]
    def col(a): return t[0][0]*a[0][1]-t[0][1]*a[0][0]
    d=[(G*(1+U),1),(G*(1+2*U),1),(q[1],q[0]),(row(k),row(b)),(col(k),col(b)),(q[0]-q[2],q[0])]
    rho=t[0][1],q[0]*t[0][0]
    a=(1+U,U-4,5-2*U)
    ep=2+4*U
    p0,p1,p2=2*(3*V-2)*(1+V)-2*FEED,-2*(3*V-2)*(2+V)+4*FEED,2*(3*V-2)-FEED
    rows=[]
    for i,(x,z) in enumerate(d[:4]):
        w=tuple(d[j] for j in range(5) if j!=i)
        e=G*z*signed((d[5],)+w)
        f=(x*d[5][1]-z*d[5][0])*signed(w+(None,))
        h=G*z; y=z-x
        be=6*BETA*FEED*h*f-((-6*FEED-3*BETA*p1-2*p2*(BETA-1))*h+(6*FEED-2*p2*(BETA+1))*y)*e
        ze=6*BETA*h*(p0*h*h+p1*h*y+p2*y*y)*f-((-6*BETA*p0)*h**3+(6*BETA*(p0-p1))*h*h*y+(3*BETA*p1-6*BETA*p2)*h*y*y+2*BETA*p2*y**3)*e
        v=-6*a[0]*h**3+6*(a[0]-a[1])*x*h*h+(3*a[1]-6*a[2])*x*x*h+2*a[2]*x**3
        scale=ep
        if i==3:
            an,az=d[2]
            ad=G*az
            rn,rd=rho
            v=rn*ad*v-6*rd*(x*ad-an*h)*(a[0]*h*h+a[1]*x*h+a[2]*x*x)
            scale*=ad*rn
        rows.append([v*be,scale*h*ze,scale*y*ze])
    return [det(rows[:i]+rows[i+1:]) for i in range(4)],d,rows

def calc(repo):
    digests={}
    def blob(rel):
        data=subprocess.check_output(["git","-C",str(repo),"show",f"{REV}:{rel}"])
        digests[rel]=sha256(data).hexdigest()
        return data.decode()
    assert (U*U-2*U-1)%P==0
    tensor_list=[]
    for i in range(19):
        raw=blob(f"{LEAN}/SDIRK8ValuationClockP{i:02d}.lean")
        assert f"def q{i} : List ZP" in raw
        q=ast.literal_eval(raw.split(":=",1)[1].rsplit("end ",1)[0].strip())
        tensor_list.append(horner(U+V,[sum(j)%P for j in q]))
    tensor=horner(U*V,tensor_list)
    p=U**3*(U-1)**2*(U-2)
    guard=G**4*p*V**3*(V-1)**2*(V-2)
    co,S,ms,clocks,rows=legacy_section(blob)
    raw=four_minors()
    assert raw==co, "aligned signed deleted-column vectors"
    q=[v//guard for v in raw]
    curve=(q[0]*q[3]-q[1]*q[2])//guard
    c=pow(2,46,P)*pow(7,4,P)%P
    assert curve==S==c*tensor, "original curve versus live tensor"
    assert len(tensor.c)-1==18
    inc,clk,rows2=native_incidences(q)
    assert clk==clocks, "clock pair order/orientation"
    assert rows2==[[2*x for x in row] for row in rows], "doubled clean archive rows"
    assert inc==[8*x for x in ms], "literal orientation of doubled incidence minors"
    assert [len(v.c)-1 for v in ms]==[351,351,303,252]
    units=[]
    for j in (3,2,1,0):
        qg,a,b=xgcd(tensor,inc[j])
        assert tensor*a+inc[j]*b==qg
        units.append((j,len(qg.c)-1))
        if qg==1:
            break
    assert qg==1, "no paid unit section"
    return {
        "public_source_commit":REV, "sources_sha256":dict(sorted(digests.items())),
        "prime":P, "u":U, "g":G, "tested_gcd_degrees":units,
        "incidence_omitted_row":j, "legacy_curve_scale_times_tensor":c,
        "tensor_V_coefficients":tensor.c, "doubled_incidence_V_coefficients":inc[j].c,
        "bezout_tensor_multiplier":a.c,"bezout_incidence_multiplier":b.c,
        "cofactors_V_coefficients":[v.c for v in q]
    }

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--emit",action="store_true")
    a=p.parse_args()
    receipt=calc(a.repo.resolve())
    data=(json.dumps(receipt,sort_keys=True,separators=(",",":"))+"\n").encode()
    path=HERE/"section.json"
    if a.emit:
        assert not path.exists()
        path.write_bytes(data)
    else:
        assert path.read_bytes()==data
    print(f"F{P}, U={U}, g={G}: S V-degree {len(receipt['tensor_V_coefficients'])-1}, "
          f"lc {receipt['tensor_V_coefficients'][-1]}, I[{receipt['incidence_omitted_row']}] "
          f"V-degree {len(receipt['doubled_incidence_V_coefficients'])-1}, "
          f"gcd degrees {receipt['tested_gcd_degrees']}")
    print("Exact original and archive coefficient cross-checks; Bézout multipliers checked;",
          sha256(data).hexdigest())

if __name__=="__main__":
    main()
