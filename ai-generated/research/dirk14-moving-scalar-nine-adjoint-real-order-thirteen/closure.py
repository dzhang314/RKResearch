from eightsuffix import *
from itertools import combinations,permutations
import sys
X=P([Z,O])
def hp(xs):
 p=P([O])
 for z in xs:p*=X-z
 return p
def detp(rows):
 return sum((sg*prod((rows[i][j]for i,j in enumerate(p)),start=P([O]))for p,sg in perms(len(rows))),P([]))
def syres(f,g,m,n):return M([[f[i-j]if 0<=i-j<=m else Z for i in range(m+n)]for j in range(n)]+[[g[i-j]if 0<=i-j<=n else Z for i in range(m+n)]for j in range(m)]).det()
def jet(p,ss4,sw,extra=False):
 U,_,_=proof(p);oo,ts,F,qn,k,pc,HH,lr,_,_=rig(list(map(D,U)),True);s=U[3];n,m=(U[5],U[4])if sw else(U[4],U[5]);pm=P([z.v for z in pc]);sv=make(U,sw);V,_=certtail(sv,ss4);th,d,w,u=V;pb,v,mu,mm,nn=sv(list(map(D,V)),True);pb=P([z.v for z in pb]);v=v.v;mu=[t.v for t in mu];mm=[t.v for t in mm];nn=[t.v for t in nn]
 def bdet(h):
  nn=[Z,h]
  for j in range(1,6):nn.append(u*nn[-1]+mm[j])
  return M([[nn[j],mm[j],mm[j+1],nn[j+1]/(j+1),mm[j+1]/(j+1)]for j in range(1,6)]).det()
 qa=nz((bdet(O)+bdet(-O)-2*bdet(Z))/2);assert 0 in bdet(nn[1])
 M4=[[nn[j],mm[j],mm[j+1],nn[j+1]/(j+1)]for j in range(1,6)];R=[mm[j+1]/(j+1)for j in range(1,6)];ix=max(combinations(range(5),4),key=lambda t:float(abs(M([M4[i]for i in t]).det())));sol=M([M4[i]for i in ix]).solve(M([[R[i]]for i in ix])).entries();r=u+sol[-1];assert 0 not in r-u
 T=hp([Z,s,n,m,O])*pm;omega=lambda z:sum((sum((T[j]*z**(j-i-1) for j in range(i+1,10)),Z)/(i+1)for i in range(9)),Z)/nz(T.derivative()(z));N=(1-n)/d;L=X*(X-v)*(X-N);Y=[sum((omega(t)*t*(t-s)*pm(t)*(L*X**j).integral()((1-t)/d)for t in (n,m)),Z)for j in range(4)];M6=nn+[u*nn[-1]+mm[6]];Y6=[sum((L[k]*(M6[j+k+1]-r*M6[j+k])for k in range(1,4)),Z)for j in range(4)];veto=[Y[0]*Y6[j]-Y[j]*Y6[0]for j in range(1,4)]
 E=[P([]),-P([sum((pb[k]*M6[k-l]for k in range(l+1,5)),Z)for l in range(4)])]
 for j in range(1,8):E.append(X*E[-1]+pb*M6[j])
 for q in E:assert all(0 in bb for bb in q.coeffs()[4:])
 E=[P(q.coeffs()[:4])for q in E];Z7=[E[j+1]-r*E[j]for j in range(8)];Yd=[M6[j+1]-r*M6[j]for j in range(7)];B=[]
 for j in range(5):B.append([Z7[j+2]-v*Z7[j+1],P([Yd[j+2]-v*Yd[j+1]]),P([-v**(j+3)/((j+2)*(j+3))]),Z7[j+3]*(O/(j+3))-v*Z7[j+2]*(O/(j+2))])
 pp=[detp(B[:3]+[B[j]])for j in(3,4)];resultant=syres(pp[0],pp[1],5,5)
 if extra:return locals()
 return U,V,r,veto,pp,resultant
if __name__=='__main__':
 out=jet(sds,['.4818374478534893','.5722868734280101','-.8551644175781475','.23712602896792054'],0,True);print('six-rough necessary proportionality minors',*[nz(z).str(10)for z in out['veto']]);pp=out['pp']
 for p in pp:assert all(0 in t for t in p.coeffs()[6:])
 assert all(0 in t for t in pp[0].coeffs()[5:]);print('normalized seventh-site necessary minor rows, coefficient order constant to fifth',[[p[j].str(7) for j in range(6)]for p in pp]);print('degree-safe padded resultant',nz(out['resultant']).str(10))
