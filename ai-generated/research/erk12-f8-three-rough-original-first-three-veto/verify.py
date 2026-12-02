from sympy import QQ,Matrix,symbols,factor,Rational
from sympy.polys.fields import field

def gauss(M,B):
 A=[list(r)+[b] for r,b in zip(M,B)]; n=len(A)
 for k in range(n):
  i=next(i for i in range(k,n) if A[i][k]); A[k],A[i]=A[i],A[k]
  v=A[k][k]; A[k]=[x/v for x in A[k]]
  for j in range(k+1,n):
   if A[j][k]: A[j]=[x-A[j][k]*y for x,y in zip(A[j],A[k])]
 out=[None]*n
 for k in range(n-1,-1,-1): out[k]=A[k][-1]-sum((A[k][j]*out[j] for j in range(k+1,n)),A[k][k]-A[k][k])
 return out

def det(K,M):
 A=[list(row) for row in M];z,o=K.zero,K.one;d=o;n=len(A)
 for j in range(n):
  cand=[k for k in range(j,n)if A[k][j]]
  if not cand:return z
  i=cand[0]
  if i!=j:A[i],A[j]=A[j],A[i];d=-d
  w=A[j][j];d*=w
  # Explicit zero-column tricks are not needed for these five-by-five matrices.
  for i in range(j+1,n):
   if A[i][j]:
    r=A[i][j]/w
    for k in range(j+1,n):A[i][k]-=r*A[j][k]
 return d

def exceptional():
    s,z,d=symbols('s z ds');dp=-Rational(1,2)
    b=d+s*s/2
    E=((s-z)*Rational(2,3)+(z-1)*(b-s**3/3)/d)/(s-1)
    F=(z-1)*b*dp/(d*(s-1))
    M=Matrix([[1-E,s*s-E*s,z**3/3-E*z*z/2],[dp-F,d-F*s,-F*z*z/2]])
    L=factor(M[:,[0,2]].det())
    assert factor(L+z*z*(2*d+s*s)*(z-s)*(z-1)/(12*d*(s-1)))==0
    assert factor(M[:,:2].det().subs(d,-s*s/2)-s*z*(s-1)/3)==0
    d0=s*(2-3*s)/2
    X=M.subs(d,d0).col_join(Matrix([[1,s,z-z*z]]))
    assert factor(X.det()+s*z*(z-s)*(s-1)*(z-1)/(3*s-2))==0
    print('real original augmented z and p guard dispatch without an assumed invertible donor chart')

def first_three():
    K,s,z,d=field('s z ds',QQ);O,Q=K.one,K.zero
    S,Z,D=symbols('s z ds')
    dp=-O/2;b=d+s*s/2
    E=((s-z)*(2*O/3)+(z-1)*(b-s**3/3)/d)/(s-1)
    F=(z-1)*b*dp/(d*(s-1))
    ZZ=[[O-E,s*s-E*s],[dp-F,d-F*s]]
    x,y=gauss(ZZ,[z**3/3-E*z*z/2,-F*z*z/2])
    dz=x+s*y-z*z/2
    cc=[O,s,z,O];DD=[dp,d,dz,Q]
    U=[[c**j for c in cc]for j in (1,2)]+[DD]
    p=gauss([row[:3]for row in U],[O/2,O/3,Q])
    g=sum((a*c**3 for a,c in zip(p,cc)),Q)-O/4
    h=sum((a*c*d for a,c,d in zip(p,cc,DD)),Q)
    r=s**3*(s-2)/(1-2*s)
    M=U+[[c**3 for c in cc],[c*d for c,d in zip(cc,DD)]]
    N=[s*s/2,s**3/3,Q,s**4/4+r*g,r*h]
    actual=det(K,[a+[b]for a,b in zip(M,N)])
    assert factor(actual.as_expr()-D*S**2*Z*(Z-S)*(S-1)**3*(Z-1)/(4*(2*S-1)))==0
    print('true s augmented determinant is a live product, even when either quartic generator is dark')

if __name__=='__main__':
    exceptional()
    first_three()
