#!/usr/bin/env python3
"""Eight genuine real-linear repair equations, and a finite witness of their real rank; all 720 permutations."""
from itertools import permutations
from math import prod
import physical10 as b
p=9371
roots=[4312,5846,6259,7144,7942,8985]
def red(a):return int(a.p)*pow(int(a.q),-1,p)%p
def val(P,t):return sum(red(P[i])*pow(t,i,p) for i in range(len(P)))%p
def rank(A):
 M=[list(r)for r in A];m=len(M);ip=0
 for j in range(len(M[0])):
  k=next((q for q in range(ip,m)if M[q][j]),None)
  if k is None:continue
  M[ip],M[k]=M[k],M[ip];x=pow(M[ip][j],-1,p);M[ip]=[x*v%p for v in M[ip]]
  for q in range(ip+1,m):
   v=M[q][j];M[q]=[(a-v*b)%p for a,b in zip(M[q],M[ip])]
  ip+=1
  if ip==m:break
 return ip
def rk(order):
 xs=[*order,red(b.e),1]; ys=[(1-s)%p for s in xs]; sel=[(val(b.B,x),val(b.B,x)*x%p,val(b.B,x)*x*x%p,val(b.vp,x)) for x in order]+[(red(b.B(b.e)),red(b.B(b.e)*b.e),red(b.B(b.e)*b.e*b.e),red(b.ve)),(0,0,0,red(b.vt))]
 gv=[val(b.g,x)for x in order]+[red((1-b.e)**3/6),0]
 cols=[]
 for j in range(5):
  for h in range(j+3,8):
   S=[j,j+1,j+2,h]
   c=[pow(prod(ys[i]-ys[k] for k in S if k!=i)%p,-1,p)for i in S]
   assert all(sum(z*pow(ys[k],m,p) for z,k in zip(c,S))%p==0 for m in range(3))
   assert sum(z*pow(ys[k],3,p)for z,k in zip(c,S))%p==1
   t=sum(c0*gv[k]for c0,k in zip(c,S))%p
   cols.append([*sel[j],*(t*q%p for q in sel[j])])
 return rank(list(zip(*cols)))
def main():
 assert len(set(roots))==6 and all(val(b.H,x)==0 for x in roots)
 ranks=[rk(c)for c in permutations(roots)]
 assert set(ranks)=={8}
 print('prime',p,'all six distinct roots:',roots)
 print('rank of the 8 x 15 matrix in every ordering:',8,'(',len(ranks),'permutations).')
 D=b.DD;oldc=b.c
 # Fixed order-twelve obstruction: necessary contraction E3*(c^8).
 d8=b.Poly([b.dot(r,[u**8 for u in oldc]) for r in D]);fun=b.x**8-d8
 obstruction=b.U(b.g*fun)+b.ge*fun(b.e)
 assert obstruction==b.U(b.g*b.x**4*b.B)+b.ge*b.e**4*b.B(b.e) and obstruction!=0
 print('exact E3 pairing against c^8, unchanged by all paid rank-eight corrections:',obstruction)
if __name__=='__main__':main()
