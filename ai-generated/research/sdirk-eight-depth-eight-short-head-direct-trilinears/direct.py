"""Independent rooted-word recurrence, padded integer Sylvester matrices, and literal archive multiplication."""
import json
from pathlib import Path
from flint import fmpz_poly as Z,fmpz_mat
R=json.loads(Path(__file__).with_name('witness.json').read_text())
def scalar(g,w):
 # Output b contributes the exact model 1/n on a normalized order-n tree.
 a=[0]+[40320//n for n in range(1,9)]
 for op in reversed(w):
  if op is None:
   assert all(a[n+1]%n==0 for n in range(1,len(a)-1))
   a=[0]+[a[n+1]//n-g*a[n] for n in range(1,len(a)-1)]
  else:
   num,den=op;a=[0]+[den*a[n+1]-num*a[n]for n in range(1,len(a)-1)]
 return a[1]
def fee(s):return 4*s-(1+2*s-s*s)*(2-s)
def front(g,s,w):return 2*((3*s-2)*scalar(g,[None,(g*(1+s),1)]+w)-fee(s)*scalar(g,[None,None]+w))
def twin(g,s,t,w):return 2*(-(3*t-2)*front(g,s,w+[(1-g*(1+t),1),None])-fee(t)*front(g,s,w+[None,None]))
def tables(g,s,t,long):
 first=0 if long else 1
 D=twin(g,s,t,[None]*2);a=[None]*3;a[first]=(0,1);A=twin(g,s,t,a)
 c,d=1-g*(1+2*t),1-g*(1+t)
 def both(l,r):
  ops=[None]*5
  if l:ops[first]=(A,D)
  if r:ops[2],ops[3]=(c,1),(d,1)
  return front(g,s,ops)
 return twin(g,s,t,[None]*3),both(0,0)*both(1,1)-both(1,0)*both(0,1)
def mul(a,b):
 out=[Z([])for _ in range(len(a)+len(b)-1)]
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return out
def syldet(f,h,m,n):
 return int(fmpz_mat([[int(h[i-j])if j<m and 0<=i-j<=n else int(f[i-(j-m)])if j>=m and 0<=i-(j-m)<=m else 0 for j in range(m+n)]for i in range(m+n)]).det())
for z in R:
 s=z['short'];M,F,H,U,V,W=([Z(p)for p in z[n]]for n in ('M','F','H','U','V','W'))
 r1,r2,aa,bb=(Z(z[k])for k in ('R','S','alpha','beta'))
 combined=[mul(M,U),mul(F,V),mul(H,W)]
 for j in range(max(map(len,combined))):
  actual=sum((l[j]for l in combined if len(l)>j),Z([]))
  expected=Z([0]*z['gPower']+[z['target']]) if j==0 else Z([])
  assert actual==expected
 assert aa*(r1//abs(r1.content()))+bb*(r2//abs(r2.content()))==Z([0]*z['gPower']+[z['c']])
 deg=[(max(q.degree()for q in f),len(f)-1)for f in (M,F,H)]
 ((mg,my),(fg,fy),(hg,hy))=deg
 bound=max(mg*fy+fg*my,mg*hy+hg*my);bad=[0,0]
 for g in range(bound+1):
  polys=[Z([int(q(g))for q in f])for f in (M,F,H)];m,f,h=polys
  for t in range(max(fy,hy)+1):
   a,q=tables(g,s,t,False);b,p=tables(g,t,s,True);assert a==b==m(t) and f(t)==q and h(t)==p
  for i,(y,n,c)in enumerate([(f,fy,r1),(h,hy,r2)]):
   bad[i]+=int(m.degree()<my or y.degree()<n);assert syldet(m,y,my,n)==c(g)
 assert r1.degree()<=bound and r2.degree()<=bound
 print('short',s,':',bound+1,'literal diagonal sections including g=0,',max(fy,hy)+1,'literal opposite-ratio nodes apiece; two original padded determinants verified, with',bad,'leading-drop sections.')
print('All coefficient arrays checked independently using normalized rooted extensions and marks; both original three-input identities multiply out literally.')
