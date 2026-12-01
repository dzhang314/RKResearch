"""Exact chronological section for a triple constraint not closed under products."""
from sympy import Matrix, diag, ones
E=Matrix([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[-2,0,3,0]])
P=Matrix.eye(5)[:4,:]
L=Matrix([2,0,-3,0,1])
X=diag(2,3,2,4,2)
Xp=diag(2,3,2,4)
assert P*E==Matrix.eye(4)
assert L.T*E==Matrix.zeros(1,4)
assert E*ones(4,1)==ones(5,1)
assert X*E==E*Xp
v=E*Matrix([1,0,0,0])
assert (L.T*v)[0]==0 and (L.T*v.multiply_elementwise(v))[0]==6
Np=Matrix([[1,0,0,0],[2,3,0,0],[4,9,5,0],[6,7,8,9]])
N=E*Np*P
assert all(N[i,j]==0 for i in range(5) for j in range(i+1,5))
assert N*E==E*Np and N.T*L==Matrix.zeros(5,1)
w=Matrix([1,0,-1,5,2])
wp=E.T*w
for j in range(2):
    D=N.T*(X**j*w)-X**(j+1)*w/(j+1)
    Dp=Np.T*(Xp**j*wp)-Xp**(j+1)*wp/(j+1)
    assert Dp==E.T*D
assert ((w.T*X**4*ones(5,1))[0] == (wp.T*Xp**4*ones(4,1))[0])
print("Exact rightmost-pivot chronology, constants, weighted projection, and nonmultiplicative triple example.")
