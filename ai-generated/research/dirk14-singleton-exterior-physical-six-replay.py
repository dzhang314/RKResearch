#!/usr/bin/env python3
"""Pinned singleton exterior at physical six, k+=4 and 5, one shared replay."""
import ast
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv

assert __debug__ and len(argv)==2
path=Path(argv[1]).resolve()
raw=path.read_bytes()
assert sha256(raw).hexdigest()=="10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
aux=path.with_name("dirk14-external-clock-replay.py")
assert sha256(aux.read_bytes()).hexdigest()=="96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d"
source=raw.decode()
tree=ast.parse(source)
four=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=="_shared_actual_four")
old=next(n for n in ast.walk(tree) if isinstance(n,ast.FunctionDef)
         and n.name=="check_physical_fifteen_profiles")
names={"B","profile","trim","add","neg","mul","qr","mi","ring","norm","record","stage4",
       "lower","remove_monomial_profiles"}
defs=[n for n in old.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
assert len(defs)==len(names)
p=100931
S=[(1-x)%p for x in [19534,20887,49996,50936,80045,81398]]
shared=run_path(str(aux))
inv,hull,ev,card,J,det,*_=shared["helpers"](p,S)
ctx=dict(p=p,S=S,inv=inv,hull=hull,ev=ev,card=card,J=J,det=det,prod=prod,
         res=shared["binary_resultant"],permutations=permutations)
exec(compile(ast.Module(body=[four,*defs],type_ignores=[]),str(path),"exec"),ctx)
ctx["actual_four"]=ctx["_shared_actual_four"](p,S,inv,ev,card)[0]
B=ctx["B"]
ctx.update(U=B({(1,0,0):1}),V=B({(0,1,0):1}),H=B({(0,0,1):1}),
           interp=[card(range(17),u) for u in range(17)])
add,neg,mul,qr,mi,ring,norm,record,deflate=(ctx[k] for k in
    ("add","neg","mul","qr","mi","ring","norm","record","remove_monomial_profiles"))
top="            F,G,K,L=profile(*X)\n"
bottom="            JL={(i,j):J(card([0,*X],j),i) for i in X for j in X}\n"
assert source.count(top)==source.count(bottom)==1
recover=source[source.index(top):source.index(bottom)]
assert recover.count("profile(*X)")==recover.count("            scalar_guards=record(scalar_guards,gate)\n")==1
recover=recover.replace("profile(*X)","profile(*X,None)").replace(
    "            scalar_guards=record(scalar_guards,gate)\n","")
exec("def recover(X):\n    r,s,w,x=X\n"+''.join(l[8:] for l in recover.splitlines(True))+
     "    return P,gate,h,ih,v2\n",ctx)
recover=ctx["recover"]

def one(x):
    return [x%p] if x%p else []
def sc(x,v):
    return ctx["trim"]([x*a%p for a in v])
def sub(x,y):
    return add(x,neg(y))
def sumq(F):
    y=[]
    for q in F:y=add(y,q)
    return y
def sign(s):
    return (-1)**sum(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))

def operands(X,P6,h):
    red,qmul,_=ring(P6)
    def bprod(v,w):
        out=[[] for _ in range(len(v)+len(w)-1)]
        for i,a in enumerate(v):
            for j,b in enumerate(w):
                out[i+j]=add(out[i+j],qmul(a,b))
        return out
    def beval(v,x):
        t=[]
        for c in reversed(v):t=add(qmul(t,x),c)
        return t
    def bint(v):
        return [[]]+[sc(inv(j+1),a) for j,a in enumerate(v)]
    H=[red(sumq(sc(card(X,i)[k],h[i]) for i in X)) for k in range(4)]
    return red,qmul,bprod,beval,bint,H

class Exterior:
    def __init__(self,P,F):
        self.base=P
        self.red,self.qmul,_=ring(P)
        self.F=F
        self.d=len(F)-1
        self.t=self.reduce([[],[1]])
    @staticmethod
    def compact(A):
        A=A[:]
        while A and not A[-1]:A.pop()
        return A
    def reduce(self,A):
        A=self.compact(A)
        while len(A)>self.d:
            i=len(A)-1-self.d
            t=A.pop()
            for j,a in enumerate(self.F[:-1]):
                A[i+j]=sub(A[i+j],self.qmul(t,a))
            A=self.compact(A)
        return A
    def lift(self,x):
        return [x] if x else []
    def num(self,x):
        return self.lift(one(x))
    def plus(self,A,B):
        C=[[] for _ in range(max(len(A),len(B)))]
        for i,v in enumerate(A):C[i]=v
        for i,v in enumerate(B):C[i]=add(C[i],v)
        return self.compact(C)
    def scale(self,c,A):
        return self.compact([sc(c,a) for a in A])
    def minus(self,A,B):
        return self.plus(A,self.scale(-1,B))
    def times(self,A,B):
        C=[[] for _ in range(len(A)+len(B)-1)]
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                C[i+j]=add(C[i+j],self.qmul(a,b))
        return self.reduce(C)
    def product(self,ls):
        acc=[[1]]
        for a in ls:acc=self.times(acc,a)
        return acc
    def total(self,ls):
        acc=[]
        for a in ls:acc=self.plus(acc,a)
        return acc
    def eval(self,P,x):
        r=[]
        for a in reversed(P):r=self.plus(self.times(r,x),a)
        return r
    def J(self,P,x):
        return self.times(x,self.eval([self.scale(inv(i+1),a) for i,a in enumerate(P)],x))
    def gap(self,x):
        # Reciprocal of x−tau: multiply (F(T)−F(x))/(T−x) by 1/F(x).
        f=mi(sumq(sc(pow(x,j,p),a) for j,a in enumerate(self.F)),self.base)
        answer=[self.qmul(f,sumq(sc(pow(x,j-k-1,p),self.F[j])
                                for j in range(k+1,self.d+1))) for k in range(self.d)]
        assert self.times(answer,self.minus(self.num(x),self.t))==[[1]]
        return answer
    def det(self,M):
        return self.total(self.scale(sign(s),self.product(row[j] for row,j in zip(M,s)))
                          for s in permutations(range(len(M))))
    def norm(self,q):
        M=[(self.reduce([[]]*j+q)+[[]]*self.d)[:self.d] for j in range(self.d)]
        det0=sumq(sc(sign(s),self.bprod(row[j] for row,j in zip(M,s)))
                  for s in permutations(range(self.d)))
        return norm(self.base,det0)
    def bprod(self,ls):
        acc=[1]
        for x in ls:acc=self.qmul(acc,x)
        return acc

def exterior_bank(X,P6,h,active):
    red,mm,pm,ee,jp,H=operands(X,P6,h)
    addp=lambda A,B:[add(A[j] if j<len(A) else [], B[j] if j<len(B) else [])
                     for j in range(max(len(A),len(B)))]
    subp=lambda A,B:addp(A,[neg(v) for v in B])
    P4=hull(X)
    Xh=[[]]+H
    JXh=jp(Xh)
    if active:
        T=X[:3]
        ratios={i:mm(ee(JXh,one(i)),mi(red(h[i]),P6)) for i in T}
        Q=[sumq(sc(card(T,i)[k],ratios[i]) for i in T) for k in range(3)]
        R=subp(JXh,pm(Q,H))
        leader=R[5]
        constant=sub(R[4],sc(P4[3],leader))
        assert not any(subp(R,pm([one(a) for a in P4],[constant,leader])))
        unit=norm(P6,leader)
        assert unit, (X,"active leader")
        tau=mm(neg(constant),mi(leader,P6))
        lead,mod=unit,[neg(tau),[1]]
        ht=ee(H,tau)
    else:
        P=[sub(H[j] if j<4 else [],sc(P4[j]*inv(P4[0]),H[0])) for j in range(5)]
        G=subp(pm(Xh,jp(P)),pm(P,JXh))
        assert not any(G[:4]) and not any(G[9:])
        G=G[4:9]
        lead=norm(P6,G[-1])
        assert lead, (X,"silent leader")
        il=mi(G[-1],P6)
        mod=[mm(g,il) for g in G]
        ht=[]
    assert mod[-1]==[1]
    E=Exterior(P6,mod)
    gaps=[E.norm(E.minus(E.t,E.num(i))) for i in (0,1,*S)]
    assert all(gaps), (X,active,"gaps")
    hunit=norm(P6,ht) if active else 1
    assert hunit
    return E,lead,prod(gaps)%p,hunit,ht

def terminal(X,P6,h,active):
    E,leader,gaps,hunit,ht=exterior_bank(X,P6,h,active)
    tau=E.t
    gap={i:E.gap(i) for i in (0,*X)}
    bank=[]
    I=[0,*X]
    for j in range(3):
        pQ=[[] for _ in range(6)]
        for i in X:
            wt=E.times(E.lift(E.red(h[i])),E.times(E.num(pow(i,j,p)),gap[i]))
            L=card(I,i)
            for k in range(6):
                num=E.minus(E.num(L[k-1]) if k else [],E.scale(L[k],tau) if k<5 else [])
                pQ[k]=E.plus(pQ[k],E.times(wt,num))
        if active:
            # The fifth true seed gets its own anchored cardinal.
            invtau=E.product(E.scale(-1,gap[i]) for i in I)
            w0=E.times(E.lift(ht),E.times(invtau,E.product([tau]*j)))
            for k,v in enumerate(hull(I)):pQ[k]=E.plus(pQ[k],E.scale(v,w0))
        else:
            assert not E.eval(pQ,tau)
        reads={i:E.J(pQ,E.num(i)) for i in X}
        jt=E.J(pQ,tau)
        if active:
            D=[E.scale(inv(prod(i-k for k in X if i!=k)),gap[i]) for i in X]
            L=E.total(E.product([reads[i],d,E.lift(mi(E.red(h[i]),P6))])
                      for i,d in zip(X,D))
            L=E.plus(L,E.product([jt,E.lift(mi(ht,P6)),
                                  E.product(E.scale(-1,gap[i]) for i in X)]))
        else:
            L=jt
        bank.append((pQ,reads,L))
    tied=[]
    for i in X:
        row=[E.minus(bank[j+1][1][i],E.scale(i,bank[j][1][i])) for j in (0,1)]
        cof=[E.minus(bank[j+1][2],E.scale(i,bank[j][2])) for j in (0,1)]
        tied.append(E.norm(E.det([row,cof])))
    seeded=[]
    for i in (i for i in S if i not in X):
        rows=[[c for q,r,c in bank],[E.J(q,E.num(i)) for q,r,c in bank],
              [E.eval(q,E.num(i)) for q,r,c in bank]]
        seeded.append(E.norm(E.det(rows)))
    assert all(tied) and all(seeded), (X,active,tied,seeded)
    return [leader,gaps,hunit,prod(tied)%p,prod(seeded)%p]

prefix,defs=[1]*5,[1]*2
prod_active,prod_silent=[1]*5,[1]*5
count=0
for X in permutations(S,4):
    P,gate,h,_,v2=recover(X)
    P6,roots,ds=deflate(P,X,h)
    prefix=record(prefix,gate)
    defs=record(defs,[prod(ev(v2,t) for t in roots)%p,ds])
    prod_active=record(prod_active,terminal(X,P6,h,True))
    prod_silent=record(prod_silent,terminal(X,P6,h,False))
    count+=1
assert (count,prefix,defs)==(360,[28433,28433,55619,28433,28433],[59814,45244])
assert prod_active==[17995,85591,74941,49126,66791]
assert prod_silent==[30797,87445,1,70493,3618]
print("pinned singleton physical-six shared prefix:",p,count,prefix,defs)
print("pinned singleton physical-six active exterior:",p,[count,4*count,2*count],prod_active)
print("pinned singleton physical-six silent exterior:",p,[count,4*count,2*count],
      [*prod_silent[:2],*prod_silent[3:]])
