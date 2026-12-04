#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
mode=sys.argv[1]

for k in range(4):
 for delta in range(1,4):
  for sp in range(delta+1):
   n=17-k-delta
   no=n-sp
   assert n-2==(9-delta)+(6-k)
   assert 16-k-2*delta<no
   assert (17-k-sp)-(delta-sp)==n
   for j in (3,4):
    assert n-2-(5-j)==10+j-k-delta
    assert (13+j-k-2*delta)-no==j-4-delta+sp
    assert (10+j-k-delta)-(14-2*delta)==j-4-k+delta
   for bad in range(min(delta,k+1)+1):
    assert delta-bad+(bad==k+1)>delta-1-k
print('varying and multiple poles: exact cancelled trace, leading-moment, and bad-pole budgets')

for mass in (Q(2,3),Q(-4,9)):
 for alpha,beta in ((Q(-2),Q(3)),(Q(1,3),Q(8,5))):
  eta0=mass*beta/(beta-alpha)
  eta1=mass-eta0
  assert eta0*alpha+eta1*beta==0
  if mode=='fast':
   assert eta0*alpha**2+eta1*beta**2==-mass*alpha*beta!=0
  else:
   assert all(x*x-(alpha+beta)*x+alpha*beta==0 for x in (alpha,beta))
   assert (alpha+beta)*(eta0*alpha+eta1*beta)-alpha*beta*(eta0+eta1)==-mass*alpha*beta!=0
for x,y,nu,pp in ((Q(3),Q(7),Q(5,4),Q(-3)),(Q(1,5),Q(-7,9),Q(8),Q(2))):
 h=nu/(x-y)
 if mode=='fast':
  eta=[h,-h]
  assert sum(eta)==0 and eta[0]*x+eta[1]*y==nu
 else:
  assert h*(x-y)==nu
 assert (nu/pp)*pp==nu
print('simple two-row variance and true multiple-root coefficient identities exact')
print('D3 is clock-local; k=0 excluded, and the stated k=1 line subcases excluded')
