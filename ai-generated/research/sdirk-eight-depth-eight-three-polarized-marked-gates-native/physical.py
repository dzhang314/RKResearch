"""Literal sparse contractions on all three filtration shapes, with zero reads and collided clocks."""
from random import Random
r=Random(37);counts={};n=10
for h in [3,4,5]:
 v=list(range(9));v.insert(h,h)
 a,b=[k for k in [3,4,5] if k!=h]
 counts[h]=[0,0,0]
 for trial in range(210):
  A=[[r.randint(-5,5) if v[j]<v[i] else 0 for j in range(n)]for i in range(n)]
  C=[r.randint(-3,3)for _ in v]
  if trial%2==0:
   ix=[j for j,k in enumerate(v) if k==h];C[ix[1]]=C[ix[0]]
  U=[r.randint(-5,5) if k>=3 else 0 for k in v]
  R=[r.randint(-5,5) if k<=5 else 0 for k in v]
  # Force true cancellations or exact silent fibres, retaining independent general fixtures.
  if trial%4==0:
   for i in range(n):
    for j in range(n):
     if v[i]==4 and v[j]==3:A[i][j]=0
  def W(letters):
   u=U[:]
   for op in letters:
    if op=='N':u=[sum(x*y for x,y in zip(row,u))for row in A]
    elif op!='I':
     k=0 if op=='C'else op
     u=[(c-k)*t for c,t in zip(C,u)]
   return sum(t*z for t,z in zip(R,u))
  def pick(op,op2):
   t=['N']*3;t[a-3],t[b-3]=op,op2
   return W(t)
  l=C[v.index(a)];s=C[v.index(b)]
  assert W('NNN')==pick(l,'N')==pick('N',s)==pick(l,s)==0
  d=pick('I','N');assert pick('N','I')==d
  f,k=pick('C','N'),pick('N','C');assert f==l*d and k==s*d
  assert d*d*pick('C','C')-d*(f*pick('I','C')+k*pick('C','I'))+f*k*pick('I','I')==0
  counts[h][int(bool(d))]+=1
  counts[h][2]+=int(len(set(C[j]for j in range(n)if v[j]==h))==1)
for h,c in counts.items():
 assert min(c)>0
 print(f'doubled level {h}: {sum(c[:2])} literal matrices, {c[0]} zero and {c[1]} nonzero two-hop contractions, {c[2]} coincident double clocks')
print('Regression matrices test filtration on original signed row and column; they need not satisfy order eight.')
