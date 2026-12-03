"""Degree-seven, then sextic and sextic, for physical marker 1, 2, or 3."""
from setup import tools44
CV,DK=tools44()
P=CV.P

class Geometry:
    def __init__(self,G,M,mode):
        CV.types(G,mode)
        self.G,self.M=G,M
        self.at,self.nz,self.val=G['at'],G['nz'],G['val']
        self.zero,self.one=self.val(0),self.val(1)
        self.Z=P([self.zero,self.one])

    def initial(self,a,mi):
        assert mi in (0,1,2)
        D=self.M['D']; Bs=self.M['B'][mi]
        fi=[self.at(D[i+1:],a)*a**i for i in range(6)]
        C=[sum(fi[i]*self.val(b[j]) for i,b in enumerate(Bs) if j<len(b))
           for j in range(max(map(len,Bs)))]
        assert len(C)==(11,11,13)[mi] and self.nz(C[-1])
        return P(C)

    def fourth(self,a,mi,x):
        nz,Z,one,zero=self.nz,self.Z,self.one,self.zero
        q=x*x-4*x+1
        assert nz(q) and all(nz(x-r) for r in (0,1,-1,2,one/2))
        y=-x*(x+1)/q
        old0=(one,x,y);S0=(one,x**3*(x-2)/(1-2*x),CV.i3(y,x)/CV.i3(one,x))
        s=old0[mi];t=a/s
        assert all(nz(v) for v in S0)
        assert all(nz(s0-s1) for j,s0 in enumerate(old0) for s1 in (zero,*old0[:j]))
        old=tuple(z for i,z in enumerate(old0) if i!=mi)
        rs=tuple(z for i,z in enumerate(S0) if i!=mi)
        fi=[self.at(self.M['D'][i+1:],a) for i in range(6)]
        Ld=Z*t-a
        assert nz(self.at(fi,t*old[0])) and nz(Ld(old[0]))
        pref=rs[0]*Ld(old[0])/self.at(fi,t*old[0])
        H=P([f*t**i for i,f in enumerate(fi)])*pref
        p3=Z*(Z-1)*(Z-x);p4=p3*(Z-y);I4=p4.integral()
        V=(Z**2*(P(3*x)-Z*(1+x))+p3*(3*y))/(2*x-1);IV=V.integral()
        eps=((Z*(6*(1-x)**2)-x*(1+x))/(5*(1-2*x)*(2-x))-y)*((1-2*x)/12)
        E=-(Z*(2*q)+x*(x+1))/(4*(x-2)*(2*x-1))-y/4
        assert nz(I4(s)) and nz(eps(zero))
        q4=CV.reduced(p4,I4,Z,s,Ld,H,V,IV,E,eps,old)
        assert len(q4.c)==8 and nz(q4.c[-1])
        return dict(s=s,t=t,old=old,rs=rs,L=Ld,H=H,p4=p4,I4=I4,V=V,IV=IV,E=E,eps=eps,q4=q4)

    def fifth(self,b,u):
        Z,nz,zero=self.Z,self.nz,self.zero
        old=b['old'];rs=b['rs'];s=b['s'];h=b['H'];l=b['L'];p4=b['p4'];I4=b['I4']
        assert all(nz(u-z) for z in (zero,*old,s)) and nz(l(u)) and nz(h(u))
        hu=h(u)/l(u); al=(hu-b['V'](u))/p4(u)
        W=b['V']+p4*al; IW=b['IV']+I4*al
        J=b['E']+b['eps']*al
        p5=p4*(Z-u); I5=p5.integral()
        old5=(*old,u); R5=(*rs,hu)
        psi=CV.lagrange(old5,[-I5(z)/c for z,c in zip(old5,R5,strict=True)])
        assert nz(psi(zero))
        q5=CV.reduced(p5,I5,Z,s,l,h,W,IW,J,psi,old5)
        assert len(q5.c)==7 and nz(q5.c[-1])
        return dict(s=s,t=b['t'],old5=old5,R5=R5,L=l,H=h,W=W,IW=IW,J=J,p5=p5,I5=I5,psi=psi,q5=q5)

    def sixth(self,b,v):
        Z,nz,zero=self.Z,self.nz,self.zero
        old=b['old5'];rs=b['R5'];s=b['s'];l=b['L'];h=b['H'];p5=b['p5'];I5=b['I5']
        assert all(nz(v-z) for z in (zero,*old,s)) and nz(l(v)) and nz(h(v))
        hv=h(v)/l(v); a5=(hv-b['W'](v))/p5(v)
        p6=p5*(Z-v); I6=p6.integral()
        assert nz(I6(s))
        old6=(*old,v); R6=(*rs,hv)
        Psi=CV.lagrange(old6,[-I6(z)/c for z,c in zip(old6,R6,strict=True)])
        assert nz(Psi(zero))
        W5=b['W']+p5*a5;IW5=b['IW']+I5*a5
        J5=b['J']+b['psi']*a5
        Q6=CV.reduced(p6,I6,Z,s,l,h,W5,IW5,J5,Psi,old6)
        assert len(Q6.c)==7 and nz(Q6.c[-1])
        return old6,Q6
