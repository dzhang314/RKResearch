"""Actual two-copy weighted reverse row equations; generic exact operations."""
class Frame:
    def __init__(self,z,o,beta=None,hb=None,line=None):
        self.Z,self.O=z,o
        R=2*o if beta is None else beta
        self.R=R
        self.ha=o/6
        self.hb=R**3/6 if hb is None else hb
        self.line=[R/(R-o),-o/(R-o)] if line is None else line
        u=(self.hb-R**3/6)/(o-R)
        d=R/2-u/R
        self.prefix=[[z],[o/2,o/2],[R-u-d,u,d]]
        self.sbase=[z,o/12,u*self.ha+d*self.hb]
    def dot(self,a,b):
        return sum((x*y for x,y in zip(a,b)),self.Z)
    def power(self,x,k):
        return x**k if k else self.O
    def mul(self,a,b):
        f=[self.Z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):f[i+j]+=x*y
        return f
    def hull(self,xx):
        p=[self.O]
        for x in xx:p=self.mul(p,[-x,self.O])
        return p
    def ev(self,a,x):
        p=self.Z
        for v in reversed(a):p=p*x+v
        return p
    def primitive(self,a,x):
        return self.ev([self.Z]+[v/(i+1)for i,v in enumerate(a)],x)
    def cards(self,xx):
        return [[a/self.ev(p,x)for a in p]for i,x in enumerate(xx)
            for p in [self.hull(xx[:i]+xx[i+1:])]]
    def interp(self,xx,v,x):
        return self.dot(v,[self.ev(l,x)for l in self.cards(xx)])
    def ratios(self,v):
        t=self.ev(self.line,v)
        return t/self.ha,(1-t)/self.hb
    def row(self,yy,T,want=None):
        # Off donor clocks 0,yy; the first two proper labels are
        # separate old overlaps 1 and R. T[j] is the true off D_j/s.
        z,o=self.Z,self.O
        X=[z]+list(yy)
        v=X[-1]
        Pa=self.hull(X)
        la,lb=self.ratios(v)
        d=la*self.ev(Pa,o)+lb*self.ev(Pa,self.R)-self.dot(Pa,T)
        s=self.primitive(Pa,v)/d if want is None else want
        u=self.base_weights(X,T,s,la,lb)
        return [u[0],s*la,s*lb]+u[1:],s,d
    def base_weights(self,X,T,s,la=None,lb=None):
        if la is None:la,lb=self.ratios(X[-1])
        return [self.primitive(p,X[-1])+s*(self.dot(p,T)-la*self.ev(p,self.O)-
                    lb*self.ev(p,self.R))for p in self.cards(list(X))]
    def defj(self,row,X,j):
        return self.dot(row,[self.power(x,j)for x in X])-X[-1]**(j+1)/(j+1)
    def three(self,x,y,z):
        Z,O=self.Z,self.O
        X=[Z,O,self.R,x]
        Ax,sx,px=self.row([x],[])
        c=self.defj(Ax,X,3)/sx
        X.append(y)
        Ay,sy,py=self.row([x,y],[Z,Z,Z,c])
        tt=[self.defj(Ax,X[:4],4)/sx,self.defj(Ay,X,4)/sy]
        X.append(z)
        Az,sz,pz=self.row([x,y,z],[Z,Z,Z,c,self.interp([x,y],tt,z)])
        sg=self.sbase+[sx,sy,sz]
        rr=[self.dot(Ax,sg)/sx,self.dot(Ay,sg)/sy]
        eq0=self.dot(Az,sg)-sz*self.interp([x,y],rr,z)
        tv=[self.defj(a,X[:i+4],5)/sg[i+3]for i,a in enumerate([Ax,Ay,Az])]
        r2=[self.dot(a,[v*s for v,s in zip(X,sg)])/sg[i+3]for i,a in enumerate([Ax,Ay,Az])]
        return X,self.prefix+[Ax,Ay,Az],sg,[px,py,pz],c,tt,tv,rr,r2,eq0
    def four(self,x,y,z,w):
        X,rows,S,piv,c,t4,t5,r0,r1,eq0=self.three(x,y,z)
        zz=self.Z
        T=[zz,zz,zz,c,self.interp(X[3:5],t4,w),self.interp(X[3:6],t5,w)]
        Aw,sw,pw=self.row([x,y,z,w],T)
        X=X+[w];S=S+[sw]
        e0=self.dot(Aw,S)-sw*self.interp(X[3:5],r0,w)
        e1=self.dot(Aw,[x*s for x,s in zip(X,S)])-sw*self.interp(X[3:6],r1,w)
        return X,rows+[Aw],S,piv+[pw],(eq0,e0,e1)
