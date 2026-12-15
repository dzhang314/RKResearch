
#!/usr/bin/env python3
"""Zero masks (also a mask at old tau), on the complementary early-old frames."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
p=run_path(str(base/"sdirk16-nonsparse-masked-terminal-second-old.py"))
P=p["p"]
Ball,one,zero,peval,cover,sep,margin,K,C,R0,R1,R2,VT,det,bracket,val=(
    p[k] for k in ("Ball","one","zero","peval","cover","sep","margin","K0","C",
                  "R0","R1","R2","VT","det","bracket","val"))
M,hull,mul,add,scale,RT,mu=(P[k] for k in ("M","hull","mul","add","scale","RT","mu"))

def sep_clocks(xs):
    for i,x in enumerate(xs):
        for y in xs[:i]:sep(x-y)

def cut_data(a, T, y=None):
    if y is None:
        y=(2*a+1)/3
    s=sep(peval(K,a))
    va=3*s
    u=va*(1+(a-y-2)*C(a,s))
    def gate(R):
        f,B=bracket([a],[[v]for v in R],[y])
        return u*B[0]+va*f[0]
    U=VT(T)
    R=RT(T)
    w=sep(gate(U))
    b=sep(val(a,R,y))
    Hr=[add(scale(F,w),scale(U,-gate(F)))for F in (R0,R1,R2)]
    B=[val(a,F,y)for F in Hr]
    G=[add(scale(F,b),scale(R,-v))for F,v in zip(Hr,B)]
    return y,G,B,w*b

def normalization(old,y,tt,G,b):
    r=old[tt]
    H=hull([v for i,v in enumerate(old)if i!=tt]+[y])
    Q=hull(old)
    v=peval(G,r)
    g=sep(peval(K,r))
    s=sep(peval(K,old[1]))
    ratio=peval(mu(K),y)/(sep(C(y,s))*g)
    return [v*(M([zero]*j+H)+ratio*M([zero]*j+Q))-b*peval(H,r)*r**j
            for j in range(3)]


def emit_cuts(a,T,sites,indices):
    old=[one,a,4*one-a]
    y=sites[3]
    Q=hull(old)
    s=sep(peval(K,a))
    hh=3*s*sep(C(y,s))
    def cardinal(j):
        return sep(M(hull([v for i,v in enumerate(sites)if i!=j])))
    dy=cardinal(3)
    la=-dy*peval(mu(K),y)/sep(C(y,s))
    R=RT(T)
    B=sep(val(a,R,y))
    J=P["prior"]["JN"]
    # Erases both the first and second live coordinates.
    f=add(mul([-a,one],K),scale(Q,(a-y)/hh))
    F=J(f)
    b=val(a,F,y)
    out=[]
    def basis_at(f,r):
        return (peval(f,r)-peval(Q,r)*(f[4]*(r+5)+f[3])
                +peval(f,one)*(r-a)*(r-old[2]))/s
    for i in indices:
        r=sites[i]
        u=la/cardinal(i)
        out.append(B*(peval(mu(f),r)+u*(r-a-basis_at(F,r)))
                    +b*(u*basis_at(R,r)-peval(R,r)))
    return out

def unmasked_for_frame(a,T,d,t,y=None):
    old=[one,a,4*one-a]
    y,G,B,hb=cut_data(a,T,y)
    sep_clocks(old+[y])
    Qd=[peval(F,d)for F in G]
    tau=-(Qd[1]+T*Qd[2])/sep(Qd[2])
    H=hull(old+[y,tau])
    w=M([zero]+H)/sep(M(H))
    sep_clocks(old+[y,tau,w])
    vf=emit_cuts(a,T,old+[y,tau,w],[2-t,5])

    gg=add(G[0],scale(G[1],d),scale(G[2],d*d))
    b=-peval(B,d)
    H=hull(old+[y])
    n0,n1,n2=[M([zero]*j+H)for j in range(3)]
    r0,r1,r2=normalization(old,y,t,gg,b)
    den=sep(n0*r1-n1*r0)
    p0=(n1*r2-n2*r1)/den
    p1=(n2*r0-n0*r2)/den
    delta=p1*p1-4*p0
    if delta.hi<0:
        return vf,[]
    S=P["square_root"](delta)
    w,x=(-p1-S)/2,(-p1+S)/2
    sep_clocks(old+[y,w,x])
    return vf,emit_cuts(a,T,old+[y,w,x],[4,5])

def run():
    cuts=[list(map(p["as_ball"],f))for f in p["basis"]()]
    cnts=[0,0,0]
    out=[[],[]]
    for t in (0,2):
        frames=cover(p["project"](t,cuts),120)
        assert len(frames)==(6 if t==0 else 8)
        for a in frames:
            old=[one,a,4*one-a]
            vf,vo=unmasked_for_frame(a,old[t],old[2-t],t)
            out[0].extend(vf)
            out[1].extend(vo)
            cnts[0]+=1
            cnts[1 if vo else 2]+=1
    assert cnts==[14,13,1] and list(map(len,out))==[28,26]
    assert min(map(margin,out[0]))>8*Ball.unit
    assert min(map(margin,out[1]))>64*Ball.unit
    print("Complementary old terminal: 14 non-old and 13 old penultimate lifts, "
          "one negative discriminant; 28+26 paid third-row cuts.")
if __name__=="__main__":run()
