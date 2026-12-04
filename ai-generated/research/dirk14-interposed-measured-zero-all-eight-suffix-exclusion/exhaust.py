from init import *
from intereight import *
from itertools import permutations
def detP(rows):
 return sum(((-1)**sum(pm[i]>pm[j]for i in range(4)for j in range(i+1,4))*prod((rows[i][a]for i,a in enumerate(pm)),start=P([O]))for pm in permutations(range(4))),P([]))
def exhaustion():
 E=[P([]),-K]
 for j in range(1,6):E.append(X*E[-1]+pb*mu[j])
 # Make a structural upper degree bound without relying on interval cancellation.
 E=[P([f[i]for i in range(4)])for f in E]
 rows=[[E[j+2]-v*E[j+1],P([mu[j+2]-v*mu[j+1]]),E[j+3]*(O/(j+3))-v*E[j+2]*(O/(j+2)),P([-v**j/((j+2)*(j+3))])]for j in range(4)]
 R=detP(rows);nz(R[4]);zero(R[5]);zero(R[6]);R=P([R[i]for i in range(5)])
 ws=[eighth(sw)[0][-1]for sw in ('.05773189','.84108462')];U=prod(((X-w)**2 for w in ws),start=P([O]));res,rr=divmod(R,U)
 for tt in rr.coeffs():zero(tt)
 print('physical R before removing known double roots', [z.str(9)for z in R.coeffs()]);print('quotient',[z.str(9)for z in res.coeffs()])
 return res
if __name__=='__main__':exhaustion()
