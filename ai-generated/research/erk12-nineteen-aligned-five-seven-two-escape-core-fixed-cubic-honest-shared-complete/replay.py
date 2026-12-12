#!/usr/bin/env python3
import flint as F, math
from itertools import combinations
def case(QK,t,u,p,a,b,L,ss,rr,e,alpha,gamma,q,s):
    zk=QK(0);one=QK(1);Q=F.fq_default_poly_ctx(QK);X=Q([zk,one])
    PP=lambda x:x*x-ss*x+rr
    rat=lambda x:L*x/PP(x)
    def solve(M,ys):
       M=[list(v)+[y]for v,y in zip(M,ys)]
       n=len(M)
       for i in range(n):
           q0=next(j for j in range(i,n)if M[j][i]!=0)
           M[i],M[q0]=M[q0],M[i]
           piv=M[i][i];M[i]=[a/piv for a in M[i]]
           for j in range(n):
               if j!=i:
                   w=M[j][i];M[j]=[a-w*b for a,b in zip(M[j],M[i])]
       return [v[-1]for v in M]
    def lag(x,qs,ys):
       r=Q([]) if isinstance(x,type(X)) else zk
       for i,y in enumerate(ys):
          for j,z in enumerate(qs):
             if i!=j:y=y*(x-z)/(qs[i]-z)
          r+=y
       return r
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),zk)
    def mk(y7,y8h):# y7 h flag; y8 fixed q for the matched test.
       Y=[t,u,p,p,a,b,q,q]
       be=[-one/t,(2*t-p)/(t*(p-2*u)),(3*p*p-4*p*(u+t)+6*u*t)/(t*p*(p-2*u)),one,rat(a),rat(b),rat(q) if y7 else one,rat(q) if y8h else one]
       h=[one,one,one,zk,one,one,one if y7 else zk,one if y8h else zk]
       mark=lambda r:[a*b for a,b in zip(Y,r)]
       by=mark(be);by2=mark(by);by3=mark(by2);by4=mark(by3);hy=mark(h);hy2=mark(hy);hy3=mark(hy2)
       N=[[zk]*8,[(by[1]+h[1])/(2*be[0]),zk,zk,zk,zk,zk,zk,zk]]
       def taps(inp,rhs,n):
           return solve([a[:n] for a in inp],rhs)+[zk]*(8-n)
       hh1=[dot(r,h)for r in N]; bb1=[dot(r,by)-by2[i]/3 for i,r in enumerate(N)]
       H1=lambda x:lag(x,[t,u],hh1);B1=lambda x:lag(x,[t,u],bb1)
       N.append(taps([be,h],[(by[2]+h[2])/2,H1(p)],2))
       hh2=[dot(r,hy)for r in N];bb2=[dot(r,by2)-by3[i]/4 for i,r in enumerate(N)]
       H2=lambda x:lag(x,[t,u,p],hh2);B2=lambda x:lag(x,[t,u,p],bb2)
       Nb=[(x*b0+h0)/2 for x,b0,h0 in zip(Y,be,h)]
       Nh=[h0*H1(x)for x,h0 in zip(Y,h)]
       Nhy=[h0*H2(x)for x,h0 in zip(Y,h)]
       Nby=[x*x*b0/3+h0*B1(x)for x,b0,h0 in zip(Y,be,h)]
       Nby2=[x*x*x*b0/4+h0*B2(x)for x,b0,h0 in zip(Y,be,h)]
       inps=[be,h,hy,by,by2];rhss=[Nb,Nh,Nhy,Nby,Nby2]
       for i in range(3,6):N.append(taps(inps[:i],[r[i]for r in rhss[:i]],i))
       def adv(w):return [dot(r,w)for r in N]+[zk]*(8-len(N))
       def D(r):
          ar=adv(r);yar=adv(mark(r));aar=adv(ar)
          return [x*v-u-z for x,v,u,z in zip(Y,ar,yar,aar)]
       dr=D(by2);R=lambda x:lag(x,[t,u,p,a],[dr[i]for i in [0,1,2,4]])
       assert dr[3]==0 and dr[5]==R(b)
       hats=[x+y for x,y in zip(by3,Nby2)]
       Rhs=[x*y-h0*R(x)for x,y,h0 in zip(Y,Nby2,h)]
       inps.append(hats);rhss.append(Rhs)
       assert all(adv(c)[:6]==d[:6]for c,d in zip(inps,rhss))
       return (Y,be,h,mark,by4,hy2,hy3,N,adv,inps,rhss,taps)
    Y,be,h,mark,by4,hy2,hy3,N,adv,inps,rhss,taps=mk(True,False)
    sig=adv(hy2)
    assert sig[3]!=0
    eta=-p*p/(10*t*(p-2*u))
    phi=X*X*(6*X*X-15*p*X+10*p*p)/120
    Qp=list([alpha,gamma,e])
    lam=lag(X,Qp,[phi(z)/(z*(z-p))for z in Qp])
    Bpol=[X/2,Q([]),Q([]),X*X/3,X**3/4,X**4/4]
    M=[a[:6]for a in inps]
    qpol=[]
    zero=[zk]*8
    for f,model,s0 in [(hy3,Q([]),zero),(sig,Q([]),zero),(by4,X**5/6,mark(by4))]:
       # f as a linear combination of six input arrays on six donors:
       coeff=solve([[v[i]for v in M]for i in range(6)],f[:6])
       poly=sum((a*b for a,b in zip(coeff,Bpol)),Q([]))-model
       truep=adv(f)[3]-s0[3]/6
       ellp=truep/sig[3]
       f0=poly+ellp*phi/eta
       val=[f0(z)/(z*(z-p)**2)for z in Qp]
       qj=lag(X,Qp,val)
       # When the other retained row is unmatched quiet q, its formula fixes the affine slope.
       ellq=-eta*poly(q)/phi(q)
       mj=(ellq-ellp)/(q-p)
       qpol.append((qj,qj+mj*lam/eta))
    rankrows=[[lam[i]for i in range(3)]]+[[qj[i]for i in range(3)]for qj,f0 in qpol]
    def det3(rows):
       a,b,c=rows
       return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    from itertools import combinations
    rr0=any(det3(T)!=0 for T in combinations(rankrows,3))
    cands=[v for qj,v in qpol]
    gc=cands[0].gcd(cands[1]).gcd(cands[2])
    unmatchedquiet=(max(P.degree()for P in cands)==2 and gc.degree()==0)
    ret=[rr0,unmatchedquiet]
    for flag in [True,False]:
       Y,be,h,mark,by4,hy2,hy3,N,adv,inps,rhss,taps=mk(flag,not flag)
       N.append(taps(inps,[i[6]for i in rhss],6))
       sig=adv(hy2)
       base=[h]
       for _ in range(4):base.append(mark(base[-1]))
       base += [sig,mark(sig)]
       oldtests=[[v[i]for v in base]for i in range(7)]
       pred=[]
       for f,m0 in [(hy3,[zk]*8),(sig,[zk]*8),(by4,[r/6 for r in mark(by4)])]:
          old=[a-b for a,b in zip(adv(f),m0)]
          coeff=solve(oldtests,old[:7])
          pr=[]
          for tau in [zk,one]:
             new=taps(inps,[a[7]-tau*b[6]for a,b in zip(rhss,inps)],6)
             new[6]=tau
             signew=dot(new,hy2)
             expected=dot(coeff,[v[7]for v in base[:5]]+[signew,q*signew])
             pr.append(dot(new,f)-m0[7]-expected)
          pred.append((pr[0],pr[1]-pr[0]))
       ob=[a0*b1-a1*b0 for (a0,a1),(b0,b1)in combinations(pred,2)]
       ret.append(tuple(int(x!=0)for x in ob))
    return ret

def check(pr):
 C=F.fmpz_mod_poly_ctx(pr);XX=C([0,1]);D=C([-1,20,-120,300,-330,132])
 roots=[int(q)for q,_ in D.roots()]
 assert sorted(roots)==[66,178,327,476,588] and D.degree()==5
 assert len({0,1,*roots})==7 and all(D.derivative()(x)!=0 for x in roots)
 iv=lambda x:pow(int(x)%pr,-1,pr)
 ans={};bad=[]
 for alpha,gamma in combinations(roots,2):
  ss=alpha+gamma;rr=alpha*gamma;P=XX*XX-ss*XX+rr
  for e in roots:
   if e in [alpha,gamma]:continue
   for p in roots:
    if p in [alpha,gamma,e]:continue
    q=[z for z in roots if z not in [alpha,gamma,e,p]][0]
    for k in ["first","second"]:
     try:
      d=P(p)*(-4*p+6*e)-p*p*(2*e-p)
      s=-p*rr*(2*e-p)*iv(d)%pr
      t,u=(e,s)if k=='first' else(s,e)
      L=int(P(p))*(3*p*p-4*p*(u+t)+6*u*t)*iv(t*p*p*(p-2*u))%pr
      q0=t*p*u*iv(t*(p-2*u))%pr;q1=((t-p)*(p-2*u)-p*u)*iv(t*(p-2*u))%pr
      R3=L*XX*XX*(XX-p)+P*(q0+q1*XX)
      M,R=divmod(R3,XX-s)
      assert not R and M.degree()==2 and M.gcd(M.derivative()).degree()==0
      assert all(M(z)!=0 for z in [0,t,u,p,q,alpha,gamma])
      n=max(r.degree()for r,m in M.factor()[1])
      FK=F.fq_default_ctx(pr,n,'j')
      PK=F.fq_default_poly_ctx(FK)
      aa=[y for y,m in PK([FK(int(a))for a in M]).roots()]
      assert len(aa)==2
     except (ValueError,AssertionError,StopIteration):
      bad.append([alpha,gamma,e,p,k,'base']);continue
     O=lambda v:FK(int(v))
     for a,b in [aa,aa[::-1]]:
      try:
       vals=case(FK,O(t),O(u),O(p),a,b,O(L),O(ss),O(rr),O(e),O(alpha),O(gamma),O(q),O(s))
      except (ValueError,AssertionError,TypeError,StopIteration,ZeroDivisionError) as er:
       vals=["error",type(er).__name__,str(er)]
      if len(vals)!=4 or not vals[0]or not vals[1]or not any(vals[2])or not any(vals[3]):bad.append([alpha,gamma,e,p,k,vals])
      key=tuple(vals)
      ans[key]=ans.get(key,0)+1
 assert not bad and ans=={(True,True,(1,1,1),(1,1,1)):240},(ans,bad[:8])
 print("split prime 653: 60 fixed fixtures, both exceptional orientations and both middle orders")
 print("all 240 active-active quadratic spans have rank three on the fixed interpolating roots")
 print("all 240 unmatched quiet-active triples have constant gcd and a retained degree-two leader")
 print("all 240 fixtures in both same-clock quiet-active orders have three nonzero affine consistency determinants")
check(653)
