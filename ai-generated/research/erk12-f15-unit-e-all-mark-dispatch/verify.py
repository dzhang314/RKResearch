from fractions import Fraction as Q
from itertools import combinations

Z,W=Q(1,5),Q(-3,4)
for i,j in combinations(range(1,5),2):
    # Nonzero 2x2 minor when both M_i,M_j are live.
    ui,uj=Q(2,i+1),Q(-3,j+1)
    d=(-ui/(i+1))*(W-Z)*uj-(-uj/(j+1))*(W-Z)*ui
    assert d==(W-Z)*ui*uj*(Q(1,j+1)-Q(1,i+1))!=0
print("all six two-coordinate minors of the literal unit-e safe fourth r/P frame")

# If only U_2 and U_3 may be live and U_2!=0, the actual first
# read with U_1=0 fixes tau; the independent mixed recurrence fixes xi.
tau=-Q(1,2);xi=-Q(1,3);U2=Q(-4,7)
A=Q(2,5)
U3=tau*A*U2/(tau+Q(1,3))
assert U3==3*A*U2
W0=(1+4*xi)*U3/(3*xi*U2)
assert W0==A and W0!=W
print("zero-first-U regular exception forces physical a=w, not a signed mass assumption")

# Separate old unit recurrence with nonzero gamma gap and two paid
# zero raw moments, using an explicit independent signed three-atom rule.
T=list(map(Q,("2/3","7/4","-1/6")))
V=[(T[(i+1)%3]-T[(i+2)%3])/T[i] for i in range(3)]
U=lambda j:sum(v*t**j for v,t in zip(V,T))
assert U(1)==U(2)==0 and U(3)!=0
G=Q(4,11)
weightedK=lambda j:sum(v*t**j*(G-t) for v,t in zip(V,T))
assert weightedK(1)==G*U(1)-U(2)
assert -weightedK(1)-U(2)==-G*U(1)==0
print("non-dark third-moment old unit cardinal second read is exactly zero")
