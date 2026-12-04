from phys20 import *
from functools import lru_cache

@lru_cache(None)
def chart(case):
 Y0,cert=pj.result(case);q,d,t7=pj.eq2(list(map(D,Y0)),True);q0=newgeometry(case,20);return Y0,q,d,t7.v,q0
def varied(K,w0,roots,certify=True):
 Y,q,dd,p7,Q0=K;ell=Q0['s'];E=Q0['E'];pm=Q0['pm'];S=Q0['S'];vi=Q0['vi'];VY=Q0['vv'];zb=Q0['rb'];K0=Q0['K0'];om=Q0['om'];d=Q0['d'];wrev,u6=Q0['w'],Q0['u6'];measure=[Q0[x]for x in('sM','n','m')];lc=[q.v for q in q['ts']][:4]+[w0];old=[ell*t for t in lc];B5=hp(old);X=P([Z,O]);mult=[(z-zb)*K0(y)/nz(ww*pm.derivative()(z)**2*B5(z)*(z-p7)*y*(y-wrev)*(y-u6))for z,y,ww in zip(vi,VY,om)];eta=dp(vi,mult)/nz(sum(mult,Z));cc=Q0['Q0'];Qm=(X-eta)*(O/cc);Qb=Qm(1-d*X);H3=fit(VY,[-y*Qb(y)/nz((y-1)*K0(y))for y in VY]);hr=roots(H3,certify);hs=hr+[O,wrev,u6];tail=[1-d*t for t in hs];H6=hp(tail);C3=fit(vi,[-Qm(z)**2*S(z)/nz(ww*pm.derivative()(z)*B5(z)*H6(z))for z,ww in zip(vi,om)]);kap=1/nz(C3[3]);C2,rem=mondiv(C3,P([-p7,O]));fresh=roots(C2,certify);G=hp(old+fresh+[p7]+tail);weights=Q0['weights'];Hid=Q0['hide'];ch=Q0['cxh'];r2=E['r'];h0=E['h0'];h1=Q0['h1'];gfun=lambda z:pm(z)/nz(Qm(z))
 def rough(z):return z,kap*Qm(z)**2*S(z)/nz(pm(z)*G.derivative()(z)),cc*pm(z),gfun(z)
 def me(z,j):return z,weights[j],Z,Z
 s0,n,m=measure;rs=[me(Z,0),(ch,Z,Hid,Hid/nz(ch-eta))]+[rough(y)for y in old]+[me(s0,6)]+[rough(z)for z in fresh]+[me(n,8),rough(p7),me(m,4)]+[rough(z)for z in reversed(tail)]+[me(O,1)];c,bw,f,g=map(list,zip(*rs));h=[Z,h1]+[Z]*18;cx=[z/ell for z in c];hz=[z/ell**3 for z in h];fz=[z/ell**4 for z in f];gz=[z/ell**3 for z in g];fs=[cp(cx,j)for j in range(6)]+[hz,fz,[t*z for t,z in zip(cx,fz)]];ka,B,L=map(E.get,('ka','B','L'));low=[0,1,2,3,4,6,7]
 def lo(x,hv,fv):return[x,x*x/2,x**3/3+hv,x**4/4+ka*fv,x**5/5+B(x)*fv,fv,L(x)*fv]
 init=[row[:6]+[Z]*14 for row in E['a'][:6]];A6=sole(M([fs[j][:7]for j in low]),lo(cx[6],hz[6],fz[6]));init.append(A6+[Z]*13);U=fit(lc[:4],[(dp(init[i],fs[5])-cx[i]**6/6)/nz(gz[i])for i in range(2,6)]);V=fit(lc[:4],[dp(init[i],fs[8])/nz(gz[i])for i in range(2,6)]);r5=dp(init[6],fs[5])-cx[6]**6/6-gz[6]*U(cx[6]);r8=dp(init[6],fs[8])-gz[6]*V(cx[6]);rho=r5/nz(r8);row7=sole(M([fs[j][:8]for j in low]+[[x-rho*y for x,y in zip(fs[5][:8],fs[8][:8])]]),lo(cx[7],Z,Z)+[cx[7]**6/6]);init.append(row7+[Z]*12);delt7=dp(init[7],fs[8]);df=[Z]*6+[r8,delt7];fout=[cp(cx,j)for j in range(7)]+[[t*x**j for t,x in zip(gz,cx)]for j in range(4)]+[[t/nz(x-zb)for t,x in zip(gz,c)]];E0=[[B*vv for B,vv in zip(bw,row)]for row in fout];delt=df+sole(M([row[8:]for row in E0]),[-dp(row[:8],df)for row in E0]);sq=dp(bw,[v*v for v in delt]);scale=sum((abs(b*v*v)for v,b in zip(delt,bw)),Z);sg=sq/nz(scale)
 if certify:
  zero(rem.coeffs());zero([dp(rr,delt)for rr in E0]);nz(s0-n);nz(eta-zb)
 return locals()
