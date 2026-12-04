"""Check the unit twelfth-stage extension on the same certified prefix."""
from verify import A, beta, clocks, adj, check, unscaled, graft, layers, solve

_, _, _, A11, q4 = solve()
cs = clocks(A11)
q3 = [4*q/(1-x) for q,x in zip(q4,cs,strict=True)]
q3 += [beta(0,3)-sum(q3,A())]
assert q3[-1]!=0 and 0 not in q3[-1].encl()
A12 = A11 + [[(a4-a3)/q3[-1] for a4,a3 in zip(q4,adj(A11,q3[:-1]),strict=True)]]
assert clocks(A12)[-1]==1 and adj(A12,q3)==q4+[A()]
layers.append({v for s in layers[-1] for v in graft(s)})
assert len(layers[-1])==115
assert check(A12,q3,3,8)==unscaled(A12,q3,3,8)==200
print('unit twelfth row, new weight:',q3[-1].encl().str(7))
print('true third Beta on twelve strict rows: 200 in each rooted recursion')
