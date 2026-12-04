from physjoint import *
from ninefull import *
import physjoint as pj
def newgeometry(case,width):
 Y,cert=pj.result(case);qq,dd,t7=pj.eq2(list(map(D,Y)),True);get=lambda k:qq[k].v;val=lambda k:[z.v for z in qq[k]];pol=lambda k:P(val(k));s=get('l');sM=get('s');n,m=get('n'),get('m');ts=val('ts');old=val('old')[:-1];cxextra=get('t6')*s;vi=val('vs');eta0=get('eta');pm=pol('pm');X=P([Z,O]);E=eval9(dict(t=ts,eta=eta0,T=pol('T'),l=s,s=sM,n=n,m=m,virtual=vi),get('t6'))
 f1=E['f1'];Q0=f1*s**4/nz(pm(s));eta=s*eta0;Qm=(X-eta)*(O/Q0);gfun=lambda z:pm(z)/nz(Qm(z));d=get('d');w=get('q');u6=get('e');th=get('th');hh=[th,d,w,u6];r=get('r');rb=1-d*r;S=X-rb;RB=S(1-d*X);Qb=Qm(1-d*X);pb=pm(1-d*X);v=get('v');M5=val('M5');M6=val('N');mu=val('mu');weights=val('weights');om=val('om');K0=pol('kr');vv=val('zb');physical=t7.v
 H3=fit(vv,[-t*Qb(t)/nz((t-1)*K0(t))for t in vv]);hseeds=[['.52518886','1.14841016','-2.49378512'],['.57169515','1.16186443','-1.37975341']][case];hr=[isolated(H3,t)for t in hseeds];hs=hr+[O,w,u6];tail=[1-d*t for t in hs];B5=hp(old);H6=hp(tail);C3=fit(vi,[-Qm(a)**2*S(a)/nz(ww*pm.derivative()(a)*B5(a)*H6(a))for a,ww in zip(vi,om)]);kap=1/nz(C3[3]);C2,rem=mondiv(C3,P([-physical,O]));zero(rem.coeffs());fseed=[['.1188263','.70157648'],['.10113454','.5233766']][case];fresh=[isolated(C2,z)for z in fseed];G=hp(old+fresh+tail+[physical]);Rg=lambda z:(z,kap*Qm(z)**2*S(z)/nz(pm(z)*G.derivative()(z)),Q0*pm(z),gfun(z))
 def measured(z,k):return z,weights[k],Z,Z
 h1=E['h0']*s**3;hide=E['f'][1]*s**4;cxh=s*E['c'][1];extra=(cxextra,Z,Q0*pm(cxextra),gfun(cxextra));rr0=[measured(Z,0),(cxh,Z,hide,hide/nz(cxh-eta))]+[Rg(t)for t in old];rows=rr0+([extra]if width==21 else[])+[measured(sM,6)]+[Rg(t)for t in fresh]+[measured(n,8),Rg(physical),measured(m,4)]+[Rg(t)for t in reversed(tail)]+[measured(O,1)];c,bw,f,g=map(list,zip(*rows));h=[Z,h1]+[Z]*(width-2)
 for j,t in enumerate(c):
  for bb in c[:j]:nz(t-bb)
 for y in vi:
  for z in c:nz(y-z)
 nz(eta-rb);assert len(c)==width
 if width==20:
  # Remove the unweighted early donor, keep the other 7 eligible old columns and permit the measured node's diagonal.
  ids=[0,1,2,3,4,5,6,8];cf=E['inputs'];X8=M([[rr[i]for i in ids]for rr in cf[:8]]);tg=E['target'](E['e'],Z,Z);ra=sole(X8,tg[:8]);shortfall=dp(ra,[cf[-1][i]for i in ids])-tg[-1];nz(shortfall)
 # Inlet geometry below is auxiliary, not an additional stage of the final physical tableau.
 # print('geometry',case,width,'paid seventh',physical.str(12),'other live compensators',*[z.str(12)for z in fresh], 'unweighted early sixth',cxextra.str(12))
 return locals()
