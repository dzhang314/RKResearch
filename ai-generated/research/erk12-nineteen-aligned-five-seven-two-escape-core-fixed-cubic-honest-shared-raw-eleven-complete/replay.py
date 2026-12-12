#!/usr/bin/env python3
import flint as F,sympy as S,math
from itertools import combinations,permutations
def replay(K,t,u,p,a,b,l,ss,rr,x):
 z=K(0);one=K(1)
 P=lambda x:x*x-ss*x+rr; rat=lambda x:l*x/P(x)
 X=[t,u,p,p,a,b,x,x]
 be=[-one/t,(2*t-p)/(t*(p-2*u)),(3*p*p-4*p*(u+t)+6*u*t)/(t*p*(p-2*u)),one,rat(a),rat(b),rat(x),z]
 h=[one,one,one,z,one,one,one,z]
 mark=lambda v:[a*b for a,b in zip(X,v)]
 bm1=mark(be);bm2=mark(bm1);bm3=mark(bm2);bm4=mark(bm3)
 hm1=mark(h);hm2=mark(hm1);hm3=mark(hm2)
 def lag(x,qs,ys):
   res=z
   for i,y in enumerate(ys):
      for j,q in enumerate(qs):
         if i!=j:y=y*(x-q)/(qs[i]-q)
      res+=y
   return res
 def solve(inputs,ys,n,ignore_padding=False):
   M=[[v[j]for j in range(n)]+[y] for v,y in zip(inputs,ys)]
   for i in range(n):
      q=next(j for j in range(i,n)if M[j][i]!=0)
      M[i],M[q]=M[q],M[i]
      piv=M[i][i];M[i]=[v/piv for v in M[i]]
      for j in range(n):
         if j!=i:
            w=M[j][i]
            M[j]=[u-w*v for u,v in zip(M[j],M[i])]
   return [v[-1]for v in M]+([z]*(8-n) if not ignore_padding else [])
 def dot(a,b):return sum((x*y for x,y in zip(a,b)),z)
 M=[[z]*8,[ (bm1[1]+h[1])/(2*be[0]),z,z,z,z,z,z,z]]
 hh1=[dot(v,h)for v in M];aa1=[dot(v,bm1)-bm2[i]/3 for i,v in enumerate(M)]
 hh=lambda x:lag(x,[t,u],hh1)
 aa=lambda x:lag(x,[t,u],aa1)
 M.append(solve([be,h],[(bm1[2]+h[2])/2,hh(p)],2))
 hh2s=[dot(v,hm1)for v in M]; aa2s=[dot(v,bm2)-bm3[i]/4 for i,v in enumerate(M)]
 hh2=lambda x:lag(x,[t,u,p],hh2s)
 aa2=lambda x:lag(x,[t,u,p],aa2s)
 Nbe=[(q+h0)/2 for q,h0 in zip(bm1,h)]
 Ngh=[hh(q)*h0 for q,h0 in zip(X,h)]
 Ngh1=[hh2(q)*h0 for q,h0 in zip(X,h)]
 Nb1=[b0*q*q/3+aa(q)*h0 for b0,q,h0 in zip(be,X,h)]
 Nb2=[b0*q*q*q/4+aa2(q)*h0 for b0,q,h0 in zip(be,X,h)]
 lows=[be,h,hm1,bm1,bm2]
 rhs=[Nbe,Ngh,Ngh1,Nb1,Nb2]
 for i in range(3,6):
    M.append(solve(lows[:i],[o[i]for o in rhs[:i]],i))
 def N(v):return [dot(w,v)for w in M]+[z]*(8-len(M))
 def D(r):
   nr=N(r);nyr=N(mark(r));nnr=N(nr)
   return [a*b-c-d for a,b,c,d in zip(X,nr,nyr,nnr)]
 r=bm2; d0=D(r);qfun=lambda X:lag(X,[t,u,p,a],[d0[i]for i in [0,1,2,4]])
 if d0[3]!=0 or d0[5]!=qfun(b):return "early commutator",[]
 Hr=[a+b for a,b in zip(bm3,Nb2)]
 rha=[x*n-h0*qfun(x)for x,n,h0 in zip(X,Nb2,h)]
 M.append(solve(lows+[Hr],[o[6]for o in rhs+[rha]],6))
 M.append(solve(lows+[Hr,hm2],[z]*6+[one],7))
 for c,d in zip(lows+[Hr],rhs+[rha]):
    if N(c)!=d:return "low mismatch",[]
 sig=N(hm2)
 if sig[7]!=1:return "scale bad",[]
 # Check the already proved second transport and the raw-eleven scalar factor.
 k0=1-p/(2*t)
 V=[(x-p)*(b0*(x-p/2)+hh0*k0) for x,b0,hh0 in zip(X,be,h)]
 va=N(V);wh=[a+b for a,b in zip(mark(V),va)]
 om=D(wh);vv=D(va)
 if any(a!=0 for a in vv):return "second transport mismatch",[]
 b0=[h]
 for _ in range(4):b0.append(mark(b0[-1]))
 b0 += [sig,mark(sig)]
 def residue(row):
   test=[[rr[i]for rr in b0]for i in range(7)]
   # solve takes a system of rows, not columns, and attaches a zero pad by default.
   mu=solve(test,row[:7],7,True)
   return row[7]-dot(mu,[r[7]for r in b0])
 if residue(om)!=0:return "old cubic mismatch",[]
 out=[residue(N(hm3)),residue(N(sig)),residue([a-b/6 for a,b in zip(N(bm4),mark(bm4))])]
 return ("new grade6" if any(a!=0 for a in out)else "survive",out)

def run(p):
 Kp=F.fmpz_mod_poly_ctx(p);X=Kp([0,1]);D=Kp([-1,20,-120,300,-330,132])
 root=[int(z)for z,m in D.roots()]
 assert sorted(root)==[66,178,327,476,588]
 assert len({0,1,*root})==7 and D.degree()==5 and all(D.derivative()(y)!=0 for y in root)
 iv=lambda x:pow(int(x)%p,-1,p)
 stats={k:{}for k in ['first','second']}
 bad=[]
 def record(k,out0):
    d=stats[k];d[out0]=d.get(out0,0)+1
 for al,ga in combinations(root,2):
   ss=(al+ga)%p;rr=al*ga%p
   P=X*X-ss*X+rr
   for e in root:
    if e in [al,ga]:continue
    for q in root:
      if q in [al,ga,e]:continue
      for k in stats:
        try:
          if k=='first':
            t=e;u=-q*rr*(2*t-q)*iv(P(q)*(-4*q+6*t)-q*q*(2*t-q))%p
            l=int(P(q))*(3*q*q-4*q*(u+t)+6*u*t)*iv(t*q*q*(q-2*u))%p;s=u
          else:
            u=e;t=-(2*u-q)*q*rr*iv(2*u*(2*q*q-3*q*ss+3*rr)-q*(3*q*q-4*q*ss+4*rr))%p
            l=-int(P(t))*iv(t*t)%p;s=t
          qc=t*q*u*iv(t*(q-2*u))%p;ql=((t-q)*(q-2*u)-q*u)*iv(t*(q-2*u))%p
          R3=l*X*X*(X-q)+P*(qc+ql*X)
          K=R3.leading_coefficient()
          M,rem=divmod(R3,X-s);M*=iv(K)
          assert not rem and M.degree()==2 and M.gcd(M.derivative()).degree()==0
          V=l*X*(X-q*iv(2))+(1-q*iv(2*t))*P
          j1,rem=divmod(V,X-s);assert not rem
          gg=(X-e)*P
          Q,rem=divmod(Kp([1])-gg*iv(gg(q)),X-q);assert not rem
          L2=(6*X*X-9*q*X+q*q+q**3*Q)*iv(120)
          gate=(X-q)*M+4*L2*(-int(M[1])-2*X-4*j1*iv(K))
          assert gate.degree()==3 and gate.gcd(gate.derivative()).degree()==0
          assert gate.gcd(M*(X-q)*(X-t)*(X-u)*P*X).degree()==0
          md=math.lcm(*[f.degree()for f,_ in M.factor()[1]],*[f.degree()for f,_ in gate.factor()[1]])
          QK=F.fq_default_ctx(p,md,'j')
          QP=F.fq_default_poly_ctx(QK)
          ab=[vv for vv,_ in QP([QK(int(c))for c in M]).roots()]
          xx=[vv for vv,_ in QP([QK(int(c))for c in gate]).roots()]
          assert len(ab)==2 and len(xx)==3
          C=lambda v:QK(int(v))
        except (ValueError,AssertionError,StopIteration):
          record(k,'base guard')
          bad.append((al,ga,e,q,k,'base guard'));continue
        for a,b in [ab,ab[::-1]]:
          for x in xx:
            try:
              status,out=replay(QK,C(t),C(u),C(q),a,b,C(l),C(ss),C(rr),x)
              if status=='new grade6':
                 status=("new grade6",tuple(int(r!=0)for r in out))
            except (ValueError,ZeroDivisionError,StopIteration):
              status="row guard";out=[]
            record(k,status)
            if isinstance(status,str):bad.append((al,ga,e,q,k,str(a),str(b),str(x),status,list(map(str,out))))
 assert not bad and stats=={k:{("new grade6",(1,1,1)):360}for k in ["first","second"]},(stats,bad[:3])
 print("fixed split prime 653: 60 fixtures per exceptional orientation; all quadratic and cubic degrees and simple roots retained")
 print("all 720 original normalized eight-row reconstructions satisfy the old equations and invert every required matrix")
 print("all 720 violate each of the three new grade-six rows at raw eleven")
run(653)
