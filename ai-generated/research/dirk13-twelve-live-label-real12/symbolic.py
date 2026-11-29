import sympy as s
Q=s.Rational;X,Z=s.symbols('X Z');a,b=s.symbols('a b')
def interp(x,q,y):return sum(v*s.prod((y-h)/(t-h)for j,h in enumerate(x)if i!=j)for i,(t,v)in enumerate(zip(x,q)))
def causal(yy,gg,cut,mon=False):
 F=[]
 for d,fl in [(0,0),(1,0),(2,0),(3,0),(0,1),(4,0),(1,1),(5,0),(2,1)]:F.append([x**d*(g if fl else 1)for x,g in zip(yy,gg)])
 ks=(0,1,2,3,0,4,1,5,2);kind=(0,0,0,0,1,0,1,0,1);deg=[0,0,0,1,1,2,2,3,3];pp={l:[]for l in range(3,9)};res=[]
 for j in range(1,cut+1):
  x=yy[j];g=gg[j];inp=[x,x**2/2,x**3/3+g]
  for l in range(3,9):
   if len(pp[l])<deg[l]+1:break
   inp.append(s.cancel((0 if kind[l]else x**(ks[l]+1)/(ks[l]+1))+g*interp(yy[1:deg[l]+2],pp[l],x)))
  m=j+1; ii=([0,1,2,3,5,7,4,6,8][:m]if mon else list(range(m)));M=s.Matrix([F[i][:m]for i in ii]);A=M.inv()*s.Matrix([inp[i]for i in ii]);co=list(map(s.cancel,A))
  for l in [l for l in range(3,len(inp))if l not in ii]:
   res.append(s.factor(sum(u*v for u,v in zip(co,F[l][:m]))-inp[l]))
  if j<cut:
   for l in range(3,9):
    if len(pp[l])<deg[l]+1:pp[l].append(s.cancel((sum(u*v for u,v in zip(co,F[l][:m]))-(0 if kind[l]else x**(ks[l]+1)/(ks[l]+1)))/g))
 return res
if __name__=='__main__':
 y=[Q(0),Q(1),Q(-4,5),Q(1,3)];g=[Q(0),Q(1,6),a,b];r0=causal(y,g,3)[0];print('r0',s.factor(r0),flush=True)
