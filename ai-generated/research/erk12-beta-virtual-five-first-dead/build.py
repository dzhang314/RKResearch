"""Literal 19-stage rational first-Beta-nine builder."""
from pathlib import Path
import argparse, json
from head import *

X0=Q(0);T1=lambda x:(1-x)/2;T2=lambda x:T1(x)-(1-x)**2/3
def pe(P,c):
 r=z
 for a in reversed(P):r=r*c+a
 return r
def mul(a,b):
 q=[z]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,w in enumerate(b):
   q[i+j]+=u*w
 return q
def ell(a):return sum((w*o/(j+1)/(j+2)for j,w in enumerate(a)),z)
def nod(c):
 d=[o]
 for t in c:d=mul(d,[-t,o])
 return d
def literal_base():
 A,D,B,L,e,x,y=data()
 C0=list(map(H.convert,[Q(1,12),Q(5,12),Q(2,3),Q(3,4),Q(4,5)]))
 cs=[z,e,y]+C0+[o]
 NN=nod(cs)
 assert ell(NN)
 pen=ell([z]+NN)/ell(NN)
 c=[z,e,y]+C0+[pen,o]
 assert len(c)==10==len(set(c)) and x not in c
 pC=[ell(nod([t for j,t in enumerate(c)if j!=i]))/pe(nod([t for j,t in enumerate(c)if j!=i]),v)
             for i,v in enumerate(c)]
 assert all(pC) and pC[-1]
 q0,qe,py,*latep=pC
 assert all(sum(w*v**j for w,v in zip(pC,c,strict=True))==o/(j+1)/(j+2)for j in range(11))
 u=[-o/2,-o,o/2,o]
 r=solve([[v**i for v in u[:3]]for i in range(3)],[qe*(i==0)-qe/7 for i in range(3)],H)+[qe/7]
 assert all(r)
 assert [sum(a*v**j for a,v in zip(r,u,strict=True))for j in range(3)]==[qe,z,z]
 p=[q0]+[z]*5+r+[z,py]+latep
 assert len(p)==19
 V=[D[t]for t in TT]
 row=[solve(V,[o/j if size(t)==j else z for t in TT],H)for j in range(1,6)]
 def a0(c):return [sum((r*c**i for i,r in enumerate(R,1)),z)for R in zip(*row,strict=True)]
 def pad(row,n):return list(row)+[z]*(n-len(row))
 def sub(v,w):return [a-b for a,b in zip(v,w,strict=True)]
 dd=sub(pad(B,12),a0(e));ee=sub(pad(A[-1],12),a0(y))
 def a(c):
  return [v+d*c*(c-y)/(e*(e-y))+f*c*(c-e)/(y*(y-e))for v,d,f in zip(a0(c),dd,ee,strict=True)]
 assert a(e)==pad(B,12) and a(y)==pad(A[-1],12)
 for ci in c[3:]:
  AA=a(ci)
  assert all(ae(AA,D,t,H)==ci**size(t)/size(t)for t in TT)
  A.append(pad(AA,len(A)))
 assert len(A)==19
 C=[sum(row,z)for row in A]
 assert C[10:]==[x]+c[2:]
 return A,p,C,B,e,x,y

def transpose(A,p):
 return [sum((p[i]*A[i][j]for i in range(j+1,len(A))),z)for j in range(len(A))]
def dot(a,b):
 return sum((u*v for u,v in zip(a,b,strict=True)),z)
def qr(w,c):return [v*c0 for v,c0 in zip(w,c,strict=True)]
def rank(M):return len(basis(M,[z]*len(M),H))
def rpad(row,n):return list(row)+[z]*(n-len(row))

def first_pay(A,p,c):
 q=[u*T1(v)for u,v in zip(p,c,strict=True)]
 assert c[-1]==o and q[-1]==z
 # The final correction preserves the raw through-five primitives.
 before=tree(A,TT,H)
 oldrow=A[-1]
 A[-1]=[(q[j]-sum((p[i]*A[i][j]for i in range(j+1,len(A)-1)),z))/p[-1]for j in range(len(A)-1)]
 assert transpose(A,p)==q
 assert all(ae(oldrow,before,t,H)==ae(A[-1],before,t,H)for t in TT)
 return A


def Tj(j):
 return [o/(j+1)/(j+2)]*(j+1)+[-o/(j+2)]

def lift_scalar(v,p,c):
 sizes=[0,6]+list(range(11,19))
 den=sum(p[6:10],z)
 R=[z]*len(p)
 for k,i in enumerate(sizes):
  if i==6:
   for j in range(6,10):R[j]=v[k]*p[j]/den
  else:R[i]=v[k]
 return R

def scalar_nodes(c):return [c[0],c[6]]+c[11:]

def carrier(p,c,extra=None):
 cs=scalar_nodes(c);assert len(cs)==10
 pen=c[-2]
 basis_factor=lambda x:x-o if extra is None else (x-o)*(x-extra)
 vals=[basis_factor(x)/prod((x-y for y in cs if y!=x),start=o)for x in cs]
 norm=p[-2]*(T1(pen)-T2(pen))/vals[-2]
 R=lift_scalar([norm*v for v in vals],p,c)
 assert R[-2]==p[-2]*(T1(pen)-T2(pen)) and not R[-1]
 assert all(not dot(R,[v**j for v in c])for j in range(8 if extra is None else 7))
 return R

def fix_pca(A,p,c,R):
 q0=[u*T1(v)for u,v in zip(p,c,strict=True)]
 P=qr(p,c)
 L=transpose(A,P)
 W=[u*T2(v)+r for u,v,r in zip(p,c,R,strict=True)]
 d=[a-b for a,b in zip(W,L,strict=True)]
 assert not d[-2] and not d[-1]
 F=tree(A,TT,H)
 assert all(not dot(d,F[t])for t in TT)
 f=p[-2]*(c[-2]-o)
 D=[u/f for u in d[:-2]]
 A[-2]=[u+v for u,v in zip(A[-2],D,strict=True)]
 A[-1]=[u-p[-2]/p[-1]*v for u,v in zip(A[-1],D+[z],strict=True)]
 assert transpose(A,p)==q0 and transpose(A,P)==W

def seq_control(A,c,weights,targets,degrees,receivers):
 """Full true small target systems on a frozen physical prefix, then chronological controls."""
 cut=min(receivers)
 C=catalog(max(degrees))
 F=tree(A,C,H)
 mat=[[R[j]for j in receivers]for R in weights]
 assert rank(mat)==len(weights)
 corrections=[]
 for j,(R,W,n)in enumerate(zip(weights,targets,degrees,strict=True)):
  D=[a-b for a,b in zip(W,transpose(A,R),strict=True)]
  use=[t for t in C if size(t)<=n]
  if all(not dot(D,F[t])for t in use):
   corrections.append([z]*cut);continue
  try:d=solve([F[t][:cut]for t in use],[dot(D,F[t])for t in use],H)
  except AssertionError as ex:
   print('CONTROL INCOMPATIBLE',j,n,cut,ex,flush=True);return False
  assert all(not dot(d,F[t][:cut])for t in C if size(t)<=5)
  corrections.append(d)
 taps=[solve(mat,list(u),H)for u in zip(*corrections,strict=True)]
 for j,i in enumerate(receivers):
  A[i]=[a+b for a,b in zip(A[i],rpad([u[j]for u in taps],i),strict=True)]
 for R,W,n in zip(weights,targets,degrees,strict=True):
  assert all(dot(transpose(A,R),F[t])==dot(W,F[t])for t in C if size(t)<=n)
 return True

def build9():
 A,p,c,B,e,x,y=literal_base()
 first_pay(A,p,c)
 R=carrier(p,c)
 fix_pca(A,p,c,R)
 R0=transpose(A,p)
 R1=transpose(A,qr(p,c))
 R2=qr(p,[pe(Tj(2),v)for v in c])
 # The square and carrier differences are genuine low-graded conditions.
 wt=[p,qr(p,c),qr(p,[v*v for v in c]),R]
 n=[15,16,17,18]
 assert seq_control(A,c,wt,[R0,R1,R2,[z]*19],[5,5,6,6],n)
 assert transpose(A,p)==R0 and transpose(A,qr(p,c))==R1
 C7=catalog(7);G=tree(A,C7,H)
 assert all(not dot(R,G[t])for t in C7)
 print('Exact full pA,pCA and literal through-six pC²A and carrier A constraints.',flush=True)
 return A,p,c,R
def low_checks():
 A,F,B,L,e,x,y=data()
 G=tree(A[:10],TT,H)
 for n,a,b in [(4,6,6),(5,7,9)]:
  U=[t for t in TT if size(t)<=n]
  M=s.Matrix([G[t]for t in U])
  N=s.Matrix([[int(j+1==size(t))for j in range(n)]for t in U])
  assert M.rank()==a and M.row_join(N).rank()==b
  if n==5:
   pol=[]
   for v in M.T.nullspace():
    f=sum(i*X**j for j,i in enumerate(N.T*v))
    assert f.subs(X,0)==f.subs(X,s.sympify(e))==0
    assert s.integrate(f,(X,0,s.sympify(e)))==0
    pol.append([s.Poly(f,X).nth(j)for j in range(5)])
   assert s.Matrix(pol).rank()==2
   raw=s.Matrix([[(v.T*M[:,i])[0] for i in range(1,6)]for v in N.T.nullspace()])
   clocks=s.diag(*map(s.sympify,[sum(row,z)for row in A[1:6]]))
   assert raw.rank()==4 and raw.col_join(raw*clocks).rank()==5
 assert A[11][10]==H(11907,62500)
 print('Exact truthful B5/L4, low donor ranks 6/7 plus nominal 6/9, all five rough units by grade six;',flush=True)
 print('first-dead x=3/20, live y=27/100, A[y,x]=11907/62500.',flush=True)

def literal():
 low_checks()
 A,p,c,R=build9()
 params=list(map(H.convert,[0,-1,2,3]))
 theta=[z]*6+[o/prod((a-b for b in params if a!=b),start=o)for a in params]+[z]*9
 assert len(theta)==19
 assert all(not v for v in transpose(A,theta))
 field=lambda T: [str(v) for v in T]
 return {'A':[field(row)for row in A],'p':field(p),'c':field(c),
         'carrier':field(R),'theta':field(theta)}

if __name__=='__main__':
 P=argparse.ArgumentParser()
 P.add_argument('--emit',type=Path,default=None)
 args=P.parse_args()
 out=json.dumps(literal(),separators=(',',':'),sort_keys=True)+'\n'
 if args.emit is None:
  assert out==Path(__file__).with_name('literal.json').read_text()
  print('Canonical literal byte match.')
 else:args.emit.write_text(out)
