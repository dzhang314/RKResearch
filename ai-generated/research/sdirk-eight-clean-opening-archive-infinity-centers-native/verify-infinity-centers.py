"""Exact weighted Taylor blocks of the actual reciprocal clock tensor.

All coefficients are computed in Z[U]/(U^2-2U-1) before reduction.
For center c/D use Y=D*V-c and multiply the normalized clock by
D^18. Only mixed total degree at most m is computed.
"""
import argparse
import ast
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import subprocess

PARENT="829520b596858d8c833821510a765a829fb55c59"
BASE="ai-generated/lean/RKCert/ReviewedNative"
SOURCE_SHA="e681ccdfbd9e385ac956d98de007a98c3289e47f03bb4530f766d92a8a0f6cf5"
P=1031
U0=559
Z=(0,0)
U=(0,1)

def read_tensor(repo):
    out=[]; pins=[]
    for k in range(19):
        name=f"SDIRK8ValuationClockP{k:02d}.lean"
        raw=subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{BASE}/{name}"])
        m=re.search(r"def q"+str(k)+r" : List ZP:=\s*(\[.*\])\s*\n\s*end ",raw.decode(),re.S)
        assert m,name
        q=ast.literal_eval(m.group(1)); assert all(isinstance(c,int) for r in q for c in r)
        out.append(q);pins.append((sha256(raw).hexdigest(),name))
    assert sha256("".join(f"{h}  {n}\n" for h,n in pins).encode()).hexdigest()==SOURCE_SHA
    assert [len(q) for q in out]==list(range(19,0,-1))
    assert max(len(r) for q in out for r in q)==43
    return out

# Exact basis 1,U with U^2=1+2U.
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def scale(c,a): return (c*a[0],c*a[1])
def mul(a,b): return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+2*a[1]*b[1])
def power(a,n):
    out=(1,0)
    for _ in range(n):out=mul(out,a)
    return out
def residue(a):return (a[0]+U0*a[1])%P

def mixed_block(qs,c,D,m):
    coef={}
    for k,q in enumerate(qs):
        for i,row in enumerate(q):
            # D^18 (U+(c+Y)/D)^i (U*(c+Y)/D)^k.
            a0=(c,D); b0=(0,c)
            ys=[Z]*(min(i+k,m)+1)
            for r in range(min(i,m)+1):
                for s in range(min(k,m-r)+1):
                    a=mul(power(a0,i-r),mul(power(b0,k-s),power(U,s)))
                    ys[r+s]=add(ys[r+s],scale(comb(i,r)*comb(k,s)*D**(18-i-k),a))
            for j,y in enumerate(ys):
                if y==Z:continue
                for r in range(m-j+1):
                    val=row[42-r] if len(row)>42-r else 0
                    coef[r,j]=add(coef.get((r,j),Z),scale(val,y))
    low=[coef.get((r,j),Z) for j in range(m) for r in range(m-j)]
    assert all(x==Z for x in low),(c,D,m)
    block=[coef.get((m-j,j),Z) for j in range(m+1)]
    return len(low),block

def trim(a):
    a=[x%P for x in a]
    while a and a[-1]==0:a.pop()
    return a
def padd(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def pscale(a,c):return trim([c*x for x in a])
def pmul(a,b):
    if not a or not b:return []
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%P
    return trim(out)
def divmodp(a,b):
    a=trim(a);b=trim(b);assert b
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]*pow(b[-1],-1,P)%P;q[k]=c
        for i,x in enumerate(b):a[k+i]=(a[k+i]-c*x)%P
        a=trim(a)
    return trim(q),a
def bezout(a,b):
    r,s=trim(a),trim(b);ar,as_=[1],[];br,bs=[],[1]
    while s:
        q,t=divmodp(r,s)
        r,s=s,t
        ar,as_=as_,padd(ar,pscale(pmul(q,as_),-1))
        br,bs=bs,padd(br,pscale(pmul(q,bs),-1))
    assert len(r)==1 and r[0]!=0
    inv=pow(r[0],-1,P);A=pscale(ar,inv);B=pscale(br,inv)
    assert padd(pmul(A,a),pmul(B,b))==[1]
    return A,B

def main(repo):
    qs=read_tensor(repo)
    assert residue((1,2))-U0*U0%P==0
    print("parent",PARENT,"source aggregate",SOURCE_SHA)
    zeros=0
    expected=[
      (0,1,12,"3e34c64ad7fcc2893b8a4179f00c302c26d0336122886c9bd02abced2196f5e3",
       [233,961,464,215,177,629,636,351,922,450,843,317,912]),
      (1,1,3,"d3edfe7ae6e22787f2bc088a3a19f76f7a6aed6758f741400d263308ac47876d",
       [465,355,337,912]),
      (1,2,3,"1bb8599ec2827db7f9a537fb0cef3b1d34e26088628b418f75b07507e7a5ab13",
       [663,181,634,952])]
    for c,D,m,want,values in expected:
        count,block=mixed_block(qs,c,D,m);zeros+=count
        digest=sha256("".join(f"{a} {b}\n" for a,b in block).encode()).hexdigest()
        assert digest==want
        red=list(map(residue,block));assert red==values and len(trim(red))==m+1
        A,B=bezout(red,[j*red[j]%P for j in range(1,len(red))])
        print("center",f"{c}/{D}","coordinate",f"Y={D}V-{c}","scale",D**18,"m",m,"exact lower zeros",count)
        print("exact initial block sha256",digest)
        print("residue initial block (ascending)",red,"leading unit inverse",pow(red[-1],-1,P))
        print("derivative Bezout A",A,"B",B)
    assert zeros==90
    print("PASS: all 90 lower mixed coefficients exactly zero, all 3 initial blocks full-degree and squarefree at chosen residue.")
if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__);a.add_argument("--repo",type=Path,required=True)
    main(a.parse_args().repo)
