#!/usr/bin/env python3
"""Quadratic-time streaming Newton products and analytic square roots."""
from global_newton import *
from core import gzwrite

@cache
def recurrence_table(p,q,h,scale=True):
    Z=global_table(p,q);ell=scaled_table(p,q,h,scale)[3];nodes=Z['nodes']
    coeff=[];diag=[]
    for i in range(p):
        row=[]
        for j in range(i):
            e=ell[j+1]-ell[j];f=e+ell[i-1]-ell[i]
            assert e>=0 and f>=0
            row.append((h**f,h**e*(nodes[i]-nodes[j])))
        coeff.append(tuple(row))
        diag.append(tuple(h**ell[j]*shift(Z['N'][j],nodes[i],1)[0]for j in range(i+1)))
    return tuple(coeff),tuple(diag)

class FastTape:
    def __init__(self,P,data,dtype):
        self.P=P;self.coeff,self.diag=data;self.dtype=dtype;self.z=dtype(0)
        self.V=[[]for _ in P.ops];self.cols={};self.n=0;self.ops=0;self.primitive=0
    def mulc(self,v,c):
        if not c:return self.z
        if c==1:return v
        if c==-1:self.ops+=1;return -v
        self.ops+=1;return v*c
    def column(self,v,prev,i):
        col=[v]
        for j,(a,b)in enumerate(self.coeff[i]):
            w=self.mulc(prev[j],a)
            if b:
                w+=self.mulc(col[-1],b);self.ops+=1
            col.append(w)
        return col
    def dot(self,a,b):
        z=self.z
        for u,v in zip(a,b):z+=u*v;self.ops+=2
        return z
    def push(self,y,t):
        P=self.P;i=self.n;z=self.z;V=self.V
        for j,v in enumerate((*y,t)):V[j].append(v)
        for k,(op,*idx)in enumerate(P.ops[P.d+1:],P.d+1):
            a=V[idx[0]]if op!='const'else None;Z=V[k]
            if op=='const':v=self.dtype(idx[0])if not i else z
            elif op=='neg':v=-a[i];self.ops+=1
            elif op=='add':v=a[i]+V[idx[1]][i];self.ops+=1
            elif op=='sub':v=a[i]-V[idx[1]][i];self.ops+=1
            elif op in ('mul','div'):
                b=V[idx[1]]
                L=self.column(b[i],self.cols.get(k,()),i);self.cols[k]=L
                if op=='mul':v=self.dot(a,L)
                else:
                    if not L[-1]:raise DomainGuard('zero Newton quotient diagonal')
                    v=(a[i]-self.dot(Z,L))/L[-1];self.ops+=2
            elif op=='sqrt':
                if not i:
                    v=sqrt0(a[0],self.dtype);self.cols[k]=[v];self.primitive+=1
                else:
                    # V_j,i is affine in the unknown z_i, with constant r_j
                    # and coefficient d_j=N_j(c_i)h^ell_j.  The last constant
                    # r_i is the node value of the already known root prefix.
                    r=self.column(z,self.cols[k],i);d=self.diag[i]
                    B=a[i]-self.dot(Z,r[:-1]);D=r[-1];M=d[-1];self.ops+=1
                    if not M:
                        if D<=0:raise DomainGuard('sqrt derivative branch')
                        v=B/(2*D);self.ops+=2
                    else:
                        w=sqrt0(D*D+M*B,self.dtype);self.ops+=3;self.primitive+=1
                        if D>=0:v=B/(D+w)
                        else:v=(w-D)/M
                        self.ops+=2
                    col=[v]
                    for j in range(1,i+1):
                        if d[j]:col.append(r[j]+self.mulc(v,d[j]));self.ops+=1
                        else:col.append(r[j])
                    self.cols[k]=col
            else:raise ValueError('unsupported unary operation '+op)
            if self.dtype is not Q:guard(v)
            Z.append(v)
        self.n+=1
        return tuple(V[j][i]for j in P.outputs)

def fast_evaluate(P,sp,t,y,h,p,q,bits=None,scale=True,guards=True):
    A,b,_,ell,nodes,vals=scaled_table(p,q,h,scale);C,D=recurrence_table(p,q,h,scale)
    dtype=Q if bits is None else G.mpfr
    def run():
        z=dtype(0);d=P.d;ys=tuple(map(dtype,y));tt=dtype(t);hh=dtype(h);zero=(z,)*d
        AA=tuple(tuple((j,dtype(v))for j,v in row)for row in A);bb=tuple((j,dtype(v))for j,v in b)
        coeff=(tuple(tuple((dtype(a),dtype(b))for a,b in row)for row in C),tuple(tuple(map(dtype,row))for row in D))
        tape=FastTape(P,coeff,dtype);K=[];Y=[];ops=0
        for i,row in enumerate(AA):
            v=ys if not i else zero
            if row:v=tuple(x+a for x,a in zip(v,lin(row,K,d,z)));ops+=2*d*len(row)+d
            Y.append(v)
            if guards and vals[i]is not None and bits is not None:
                vv=vals[i];pv=tuple(sum(dtype(vv[j])*Y[j][k]for j in range(i+1))for k in range(d))
                verify_domain(sp,tt+hh*dtype(nodes[i]),pv)
            tc=tt if not i else dtype(h**(1-ell[i]))if i==1 else z
            K.append(tape.push(v,tc))
        out=tuple(lin(bb,K,d,z));ops+=2*d*len(bb)
        if guards and bits is not None:verify_domain(sp,tt+hh,tuple(x+a for x,a in zip(ys,out)))
        return tuple(map(Q,out)),(ops+tape.ops,tape.primitive)
    if bits is None:return run()
    with G.context(precision=bits):return run()

def exact_checks():
    # Verify each recurrence column against independent tensor product in scaled algebra.
    n=0
    for p in range(2,21):
        for q in set((p//2,p-1)):
            h=Q(3,17)
            for scale in (False,True):
                A,b,T,ell,nodes,vals=scaled_table(p,q,h,scale);C,D=recurrence_table(p,q,h,scale)
                for k in range(p):
                    v=tuple(Q(i==k)for i in range(p));prev=[]
                    for i in range(p):
                        col=[v[i]]
                        for j,(a,b)in enumerate(C[i]):col.append(a*prev[j]+b*col[-1])
                        for j,x in enumerate(col):
                            target=sum(z for a,b,z in T[i]if a==j and b==k)
                            assert x==target,(p,q,scale,i,j,k,x,target)
                        prev=col
                n+=1
    print('all streamed product columns match independent tensor through p20:',n,'scaled/unscaled tableaux',flush=True)
    m=0
    for i in (0,4,12,19):
        sp=S[i];P=AnalyticProgram(sp);t=Q(0);y=tuple(map(Q,sp['x0']));h=Q(sp['h'])/2
        for p in (6,8):
            for q in (p//2,p-1):
                u=separated_exact(P,t,y,h,p,q)
                for scale in (False,True):
                    v,_=fast_evaluate(P,sp,t,y,h,p,q,None,scale,False);assert v==u,(i,p,q,scale)
                    m+=1
    print('exact full rational maps match separated implementation',m,'scaled/unscaled cases',flush=True)
if __name__=='__main__':exact_checks()
