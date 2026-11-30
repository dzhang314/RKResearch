"""Independent rational Gram-Schmidt and inverse moment matrix; no imports from the generator."""
from fractions import Fraction as Q
def solve(M):
 n=len(M);a=[r[:]+[Q(i==j) for j in range(n)] for i,r in enumerate(M)]
 for j in range(n):
  k=next(i for i in range(j,n) if a[i][j]);a[j],a[k]=a[k],a[j];v=a[j][j];a[j]=[k/v for k in a[j]]
  for i in range(n):
   if i!=j:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
 return [r[n:] for r in a]
def ev(f,x):return sum(k*x**i for i,k in enumerate(f))
def main():
 h=[[Q(1,i+j+1) for j in range(4)] for i in range(4)];k=solve(h);ls=[]
 for n in range(5):
  if n:M=solve([[Q(1,i+j+1) for j in range(n)] for i in range(n)]);p=[-sum(m*Q(1,n+j+1) for j,m in enumerate(row)) for row in M]+[Q(1)]
  else:p=[Q(1)]
  ls.append(p)
 kr=lambda x,d:sum(k[i][j]*x**i*d**j for i in range(4) for j in range(4))
 for i in range(5):
  for j in range(5):
   x,d=Q(i,7),Q(2*j-1,3);assert (x-d)*kr(x,d)==2800*(ev(ls[4],x)*ev(ls[3],d)-ev(ls[3],x)*ev(ls[4],d))
 # Simple seven-site signed rational measure, with two individual distinct amplitudes at d.
 es=[Q(x-2,3) for x in range(7)];d=es[2];w=[Q(2),Q(-3)];f=[Q(-1),Q(5)];op=1
 for x in es:
  if x!=d:op*=d-x
 z=(sum(w)*sum(a*b*b for a,b in zip(w,f))-sum(a*b for a,b in zip(w,f))**2)*op;assert z==op*w[0]*w[1]*(f[0]-f[1])**2 and z!=0
 print('independent rational inverse-Hilbert and monic Gram-Schmidt; complete 5x5 unisolvent Christoffel grid; signed-double covariance control',z)
if __name__=='__main__':main()
