from fractions import Fraction as Q

# Both scalar substitutions with different signed physical atoms.
T=list(map(Q,("3/7","-4/5","7/6","0","-7/5")))
B=list(map(Q,("-2/13","7/11","3/17","1/7","-1/21")))
R=list(map(Q,("2/5","3/5","-5/4","7/17","4/19")))
E,W=Q(1,3),Q(-1,4)
P=lambda t,r:(E-t)*r
M=lambda j:sum(b*t**j*P(t,r) for t,b,r in zip(T,B,R))
ri=lambda j:sum(b*t**j*r for t,b,r in zip(T,B,R))
for j in range(1,6):
    ze=sum(b*t**j*(W-t)*P(t,r) for t,b,r in zip(T,B,R))
    ee=sum(b*t**j*(-t)*(W-t)*r for t,b,r in zip(T,B,R))
    assert ze==W*M(j)-M(j+1)
    assert ee==-W*ri(j+1)+ri(j+2)
print("independent signed/exterior z-unit e and z cardinal substitutions, five original degrees each")

# Exact nonzero beta on the first-moment branch and the true fourth
# correction; U4 need not vanish and is not set to zero.
G,W,U1,U4=Q(-2,5),Q(3,7),Q(5,11),Q(-13,19)
D1=U1/W; beta=-G/2
M=[None,Q(-11,15),2*beta*D1,Q(0),Q(0),-U4]
assert -M[2]==U1+(G-W)*D1 and beta
D4=Q(0);D5=-U4
delta=beta/(G-W)
assert M[5]==D5+5*delta*(G-W)*D4
r={2:M[2]/E,3:Q(0),4:Q(0),5:Q(0),6:U4}
U={1:U1,2:Q(0),3:Q(0),4:U4}
for j in (3,4):
    assert W*M[j]-M[j+1]-U[j]==-W*r[j+1]+r[j+2]-U[j]==0
assert r[2]!=0
print("live first-moment z-unit tap and both exact third/fourth receiver tails")

U3=Q(3,17)
r={2:Q(0),3:Q(0),4:Q(0),5:U3};M=[None,Q(11,8),Q(0),Q(0),-U3]
U={1:Q(0),2:Q(0),3:U3}
for j in (1,2,3):
    zz=W*M[j]-M[j+1]-U[j]
    assert zz==(W*M[1] if j==1 else 0)
    assert -W*r[j+1]+r[j+2]-U[j]==0
print("third-moment z-unit second receiver read vanishes even with live M1")
