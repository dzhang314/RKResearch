from ball import *
def crucial(s):
 M,b,N,V,U,G,S,F=setup(s)
 cm=Mat([[M[i][j]for j in cj]for i in ri]);sol=cm.solve(Mat([[-b[i]]for i in ri]))
 for j,t in zip(cj,list(sol)):
  dv=V[j]
  for i,row in enumerate(N):
   for k in range(9):row[k]+=t*dv[i][k]
 J=[a-b/4 for a,b in zip(diag(N,wp[3]),wp[4])];H=diag(N,G)
 B=U[0];d1=[v[1]-S[1]/S[0]*v[0]for v in U[:3]]
 bb=[1/(B[i]*prod(x[i]-x[h]for h in range(6)if h!=i))for i in range(6)]+[R(0)]*3
 nf=[times(N,v)for v in U[:3]];d2=times(nf,bb);rj=times(nf,J);rh=times(nf,H)
 h2=sum(q*G[i]/w[i]for i,q in zip(dg[-1][1],dg[-1][2]))
 mix=[h2*aa-bb for aa,bb in zip(rj,rh)]
 test=d1[0]*mix[1]-d1[1]*mix[0]
 assert test>0 or test<0
 print('unpaid mixed contraction sign:',test.str(10),flush=True)
 return test
if __name__=='__main__':
 for a,b in [('0.05826','0.05828'),('0.28109','0.28112'),('0.61767','0.61769'),('1.22441','1.22444')]:
  s=bracket(a,b,120);crucial(s)
