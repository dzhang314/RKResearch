from sing6full import *
def syres(f,g,lo,hi):
 return M([[f[i-j]if 0<=i-j<=lo else Z for i in range(lo+hi)]for j in range(hi)]+[[g[i-j]if 0<=i-j<=hi else Z for i in range(lo+hi)]for j in range(lo)]).det()
def detp(rows):
 return sum((sg*prod((rows[i][j]for i,j in enumerate(p)),start=P([O]))for p,sg in perms(len(rows))),P([]))
m5=M([[mm[j],mm[j+1],mm[j+1]/(j+1)]for j in range(1,4)]).det();nz(m5)
N=(1-n)/scale
L=(X*(X-v)*(X-N))
Y=[]
for j in range(4):Y.append(sum((omega(t)*t*(t-s)*pm(t)*(L*X**j).integral()((1-t)/scale)for t in (n,m)),Z))
mm6=nn+[u6*nn[-1]+mm[6]];Y6=[]
for j in range(4):Y6.append(sum((L[k]*(mm6[j+k+1]-r*mm6[j+k])for k in range(1,4)),Z))
veto6=nz(Y[0]*Y6[1]-Y[1]*Y6[0])
# At the seventh site z use canonical six-target moments, not sampled eta-dependent abscissae.
E=[P([]),-P([sum((pb[k]*mm6[k-l]for k in range(l+1,5)),Z)for l in range(4)])]
for j in range(1,8):E.append(X*E[-1]+pb*mm6[j])
for q in E:
 for u in q.coeffs()[4:]:assert 0 in u
E=[P(q.coeffs()[:4])for q in E];mo=[E[j+1]-r*E[j]for j in range(8)];M6=[mm6[j+1]-r*mm6[j]for j in range(7)];rows=[]
for j in range(5):
 A0=mo[j+2]-v*mo[j+1];C0=mo[j+3]*(O/(j+3))-v*mo[j+2]*(O/(j+2));W=M6[j+2]-v*M6[j+1];D0=-v**(j+3)/((j+2)*(j+3));rows.append([A0,P([W]),P([D0]),C0])
qq=[detp(rows[:3]+[rows[j]])for j in(3,4)]
if __name__=='__main__':
 print('necessarily nonzero simple-pole direction, six-site n veto',m5.str(9),veto6.str(9))
 print('seventh necessary',[[t.str(7)for t in p.coeffs()]for p in qq])
 print('degree-safe padded 5-by-5 Sylvester determinant',nz(syres(*qq,5,5)).str(10))
