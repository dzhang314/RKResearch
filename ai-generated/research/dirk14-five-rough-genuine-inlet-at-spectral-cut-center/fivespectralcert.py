from spectral9cert import *
def raw12(*args,detail=False):
    x,y,w=args[-3:];v,s=args[-5:-3];g=calc8(*args[:-3],detail=True);ty=type(x);o=ty(1);n=ty(0);p=g['pc'];P1=pp(p,x);pn=[q*x**j/P1 for j,q in enumerate(p)]
    l=y*y-4*y+o;z=-y*(y+o)/l;fy=y**3*(y-2)/(o-2*y);fz=y**3*(y-2)*(y+o)**2*(5*y*y-14*y+5)/l**4
    eta=-(y-o)**2/(10*(y-2));zet=(y*y-4*y+o)/(2*(y-2)*(2*y-o));rs=[o,y,z,w];fs=[pp(pn,r)for r in rs]
    def row(rr,mm):
        c=rr[-1];val=mm[-1];m=len(rr);prof=[[t**j for t in rr]for j in range(1,m+1)];tg=[(c**(j+1)-val)/(j+1)+(eta*val*(c-o)if j==4 else n)for j in range(1,m+1)]
        return solve(prof,tg)
    d4=row(rs,fs);r4=dot(d4,fs)-zet*fs[-1]*(w-o)
    B=hull([x*r for r in rs]);ps=pp(p,s);d=pp(pri([n]+p),s)/(s*ps);a0=(pp(pri(p),s)-d*ps)/p[0];M0=pp(pri(B),s)-a0*B[0]-d*pp(B,s);M1=pp(pri([n]+B),s)-d*s*pp(B,s);k=M1/(x*M0);fk=pp(pn,k)
    I=inter([n]+rs,[n]+fs);ji=pri(I);r5=pp(ji,k)-fk*pp(ji,o)+(eta*I[4]-zet)*fk*(k-o)
    T=g['se'];D=g['D'];out=g['out'][:4]+[g['out'][5]]+[T[j]-D[j]*T[3]for j in range(3)]+[fs[1]-fy,fs[2]-fz,r4,r5]
    return locals()if detail else out
def get12():
    seeds=['.057741647','.167916974','.420230177','.621082511','.244380954','.912001053','.82432791','.0541269427','.5749839526','.3842519072','.383840759','1.649992664']
    bx,jd,r,o=contraction(raw12,seeds,12,radius='1e-142');nz(jd);h=raw12(*bx,detail=True);check(h['out']+h['g']['out'],'1e-78');print('physical inlet and spectral center, 12 original equations, determinant',jd.str(11),'contraction',r.str(7));print('measured site, first rough, normalized y, fourth and fifth',*[h[t].str(14)for t in ('s','x','y','w','k')]);return h
if __name__=='__main__':get12()
