from flint import fmpz_mpoly_ctx
R=fmpz_mpoly_ctx.get(['x','y','p0','p1','p2','p3','p4']);x,y,*ps=R.gens();L=y*y-4*y+1;zn=-y*(y+1);rn=y**3*(y-2)*(y+1)**2*(5*y*y-14*y+5)
A=sum(p*x**j*((1-2*y)*y**j-y**3*(y-2))for j,p in enumerate(ps));B=sum(p*x**j*(zn**j*L**(4-j)-rn)for j,p in enumerate(ps))
def primitive(expr):
 while expr%(y-1)==0:expr=expr//(y-1)
 return expr
A,B=primitive(A),primitive(B)
if __name__=='__main__':
 print('inputs',A.degrees(),B.degrees(),len(A),len(B),flush=True)
 C=A.resultant(B,0);print('resultant',C.degrees(),len(C),flush=True)
 v,fac=C.factor();print('factors',[(q.degrees(),len(q),k,str(q)if len(q)<10 else 'general')for q,k in fac],flush=True)
