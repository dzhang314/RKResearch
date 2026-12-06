#!/usr/bin/env python3
"""Canonical normalized chain-weight coordinates for lifted weighted-mean maps."""
from pathlib import Path
import sys
OUT=Path(__file__).resolve().parent
AN=OUT.parent/'erk-near-order-hermite-global-analytic'
if not AN.exists():AN=OUT.parent/'hermite-global-analytic'
sys.path.insert(0,str(AN))
from analytic_newton import *

@cache
def chain_table(p,q):
    Z=global_table(p,q);A=Z['A'];b=Z['b'];S=Z['S'];e0=tuple(Q(i==0)for i in range(p));E=[e0]
    for j in range(1,p):E.append(tuple(j*x for x in mvm(A,E[-1])))
    B=tuple(zip(*E));I=inv_lower(B);C=mm(I,mm(A,B));w=tuple(sum(b[i]*B[i][j]for i in range(p))for j in range(p))
    assert all(B[i][j]==Q(i==j)for j in range(q+1)for i in range(p))
    assert all(B[i][j]==0 for j in range(q+1,p)for i in range(j))
    assert all(C[i][j]==(Q(1,i)if i and j==i-1 else 0)for i in range(p)for j in range(p))
    assert w==tuple(Q(1,i+1)for i in range(p))
    rows=[[]for i in range(p)]
    for j in range(p):
        for k in range(j,p):
            if j+k<=q:v=tuple(Q(i==j+k)for i in range(p))
            else:
                u=tuple(sum((m*E[j][a]*E[k][b]for a,b,m in row if E[j][a]and E[k][b]),Q(0))for row in S)
                v=mvm(I,u)
            assert not any(v[:max(j,k)])
            for i,c in enumerate(v):
                if c:
                    rows[i].append((j,k,c))
                    if j!=k:rows[i].append((k,j,c))
    cap=lambda T:max(Q(1),*(abs(x)for row in T for x in row))
    capS=lambda T:max(Q(1),*(abs(x)for row in T for j,k,x in row))
    return dict(B=B,I=I,A=C,b=w,S=tuple(tuple(sorted(r))for r in rows),capB=cap(B),capI=cap(I),capS=capS(rows),capNewtonS=capS(S),nnz=sum(map(len,rows)),nnzNewton=sum(map(len,S)))

@cache
def chain_scaled(p,q,h):
    Z=chain_table(p,q);A,b,S,ell,nodes,vals=scaled_table(p,q,h,True)
    C=[]
    for i,row in enumerate(Z['S']):
        cur=[]
        for j,k,x in row:
            e=ell[j]+ell[k]-ell[i];assert e>=0
            cur.append((j,k,x*h**e))
        C.append(tuple(cur))
    B=tuple(tuple((j,x)for j,x in enumerate(row)if x)for row in Z['B']);I=tuple(tuple((j,x)for j,x in enumerate(row)if x)for row in Z['I'])
    b=tuple((j,h**(1+ell[j])*x)for j,x in enumerate(Z['b']))
    a=tuple(h**(1+ell[i-1]-ell[i])/i if i else Q(0)for i in range(p))
    cv=[]
    for i,v in enumerate(vals):
        if v is None:cv.append(None)
        else:cv.append(tuple(sum(v[k]*Z['B'][k][j]for k in range(i+1))for j in range(i+1)))
    return B,I,tuple(C),a,b,ell,nodes,vals,tuple(cv)

class NativeTape(AlgebraTape):
    """Tensor product in chain coordinates, including value-node analytic functions."""
    def __init__(self,P,S,dtype):
        super().__init__(P,S,dtype);self.cos={};self.values={};self.dd={};self.tail=0;self.maxDegree=0
    def mulc(self,v,c):
        if not c:return self.z
        if c==1:return v
        if c==-1:self.ops+=1;return -v
        self.ops+=1;return v*c
    def dot(self,a,b):
        z=self.z
        for u,v in zip(a,b):z+=u*v;self.ops+=2
        return z
    def phi(self,k,op,a,i):
        col=[self.z]*(i+1)
        for j,l,x in self.S[i]:col[l]+=x*a[j];self.ops+=2
        if k not in self.values:self.values[k]=ValueNewton(self);self.dd[k]=[]
        W=self.values[k];row=W.push(a[i],col)
        if not i:
            v=W.lam[0]
            if op=='exp':base=(G.exp(v),)
            elif op=='log':
                if v<=0:raise DomainGuard('nonpositive log node')
                base=(G.log(v),)
            else:base=G.sin_cos(v)
            self.primitive+=1;self.dd[k].append(base);return base
        d=divided_values(op,W.lam,self.dd[k][0],self,G.get_context().precision);self.dd[k].append(d)
        return tuple(self.dot(tuple(v[j]for v in self.dd[k]),row)for j in range(len(d)))
    def push(self,y,t):
        P=self.P;i=self.n;z=self.z;V=self.V;S=self.S[i]
        for j,v in enumerate((*y,t)):V[j].append(v)
        for k,(op,*idx)in enumerate(P.ops[P.d+1:],P.d+1):
            a=V[idx[0]]if op!='const'else None;Z=V[k]
            if op=='const':v=self.dtype(idx[0])if i==0 else z
            elif op=='cos-of':v=self.cos[idx[0]][i]
            elif op=='neg':v=-a[i];self.ops+=1
            elif op=='add':v=a[i]+V[idx[1]][i];self.ops+=1
            elif op=='sub':v=a[i]-V[idx[1]][i];self.ops+=1
            elif op=='mul':
                b=V[idx[1]];v=z
                for j,l,x in S:v+=x*a[j]*b[l];self.ops+=3
            elif op=='div':
                b=V[idx[1]];D=L=z
                for j,l,x in S:
                    if l==i:D+=x*b[j];self.ops+=2
                    else:L+=x*b[j]*Z[l];self.ops+=3
                if not D:raise DomainGuard('zero algebra quotient diagonal')
                v=(a[i]-L)/D;self.ops+=2
            elif op=='sqrt':
                if not i:v=sqrt0(a[0],self.dtype);self.primitive+=1
                else:
                    D=L=M=z
                    for j,l,x in S:
                        if j<i and l<i:L+=x*Z[j]*Z[l];self.ops+=3
                        elif j<i and l==i:D+=x*Z[j];self.ops+=2
                        elif j==i and l==i:M=x
                    B=a[i]-L;self.ops+=1
                    if not M:
                        if D<=0:raise DomainGuard('sqrt derivative branch')
                        v=B/(2*D);self.ops+=2
                    else:
                        r=sqrt0(D*D+M*B,self.dtype);self.ops+=3;self.primitive+=1
                        if D>=0:v=B/(D+r)
                        else:v=(r-D)/M
                        self.ops+=2
            elif op in ('log','exp','sincos'):
                r=self.phi(k,op,a,i);v=r[0]
                if op=='sincos':
                    if k not in self.cos:self.cos[k]=[]
                    self.cos[k].append(r[1]);guard(r[1])
            else:raise ValueError(op)
            if self.dtype is not Q:guard(v)
            Z.append(v)
        self.n+=1
        return tuple(V[j][i]for j in P.outputs)


def chain_evaluate(P,sp,t,y,h,p,q,bits=None,mode='hybrid',guards=True):
    B,I,S,a,b,ell,nodes,vn,vc=chain_scaled(p,q,h);CN=recurrence_table(p,q,h,True)
    dtype=Q if bits is None else G.mpfr
    def run():
        z=dtype(0);d=P.d;ys=tuple(map(dtype,y));tt=dtype(t);hh=dtype(h)
        BB=tuple(tuple((j,dtype(x))for j,x in row)for row in B);II=tuple(tuple((j,dtype(x))for j,x in row)for row in I)
        aa=tuple(map(dtype,a));bb=tuple((j,dtype(x))for j,x in b);ops=0
        if mode=='native':
            U=tuple(tuple((j,k,dtype(v))for j,k,v in row)for row in S);T=NativeTape(P,U,dtype);vals=vc
        else:
            C,D=CN;U=(tuple(tuple((dtype(x),dtype(y))for x,y in row)for row in C),tuple(tuple(map(dtype,row))for row in D))
            T=(FastTape if bits is None else AnalyticFastTape)(P,U,dtype);vals=vn
        KC=[];KN=[];YC=[];YN=[]
        def convert(row,values):
            nonlocal ops
            if len(row)==1 and row[0][1]==1:return values[row[0][0]]
            ops+=2*d*len(row);return tuple(lin(row,values,d,z))
        for i in range(p):
            v=ys if not i else tuple(aa[i]*x for x in KC[-1]);ops+=d if i else 0
            YC.append(v)
            if mode=='hybrid':v=convert(BB[i],YC)
            YN.append(v)
            if guards and bits is not None and vals[i]is not None:
                vv=vals[i];pv=tuple(sum(dtype(vv[j])*YN[j][k]for j in range(i+1))for k in range(d));verify_domain(sp,tt+hh*dtype(nodes[i]),pv)
            tc=tt if i==0 else dtype(h**(1-ell[i]))if i==1 else z
            f=T.push(v,tc);KN.append(f)
            if mode=='hybrid':f=convert(II[i],KN)
            KC.append(f)
        out=tuple(lin(bb,KC,d,z));ops+=2*d*len(bb)
        if guards and bits is not None:verify_domain(sp,tt+hh,tuple(x+a for x,a in zip(ys,out)))
        return tuple(map(Q,out)),(ops+T.ops,T.primitive,getattr(T,'tail',0),getattr(T,'maxDegree',0))
    if bits is None:return run()
    with G.context(precision=bits):return run()

def verify_exact():
    n=0;m=0
    for p in range(2,21):
        for q in sorted(set((p//2,p-1))):
            Z=chain_table(p,q);chain_scaled(p,q,Q(3,17));print(p,q,'B/BI/tensor/Newton tensor caps',str(Z['capB']),str(Z['capI']),str(Z['capS']),str(Z['capNewtonS']),'nonzeros',Z['nnz'],Z['nnzNewton'],flush=True);n+=1
    for i in (0,4,12,19):
        sp=S[i];P=AnalyticProgram(sp);t=Q(0);y=tuple(map(Q,sp['x0']));h=Q(sp['h'])/2
        for p in (6,8,12):
            for q in (p//2,p-1):
                u=separated_exact(P,t,y,h,p,q)
                for mode in ('native','hybrid'):
                    v,w=chain_evaluate(P,sp,t,y,h,p,q,None,mode,False);assert v==u,(i,p,q,mode);m+=1
    print('Exact normalized chain tableaus',n,'rational complete-map comparisons',m)
if __name__=='__main__':verify_exact()
