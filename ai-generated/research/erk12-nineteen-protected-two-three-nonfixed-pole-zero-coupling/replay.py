from sympy import Matrix, Rational, eye

examples = [
    ([2, 2, -1, 5], [7, -7, 0, 0]),
    ([2, -1, 5, -8], [0, 0, 0, 0]),
    ([2, -1, 5, 5], [0, 0, 8, -8]),
    ([2, -1, 5, 8], [3, -1, -3, 1]),
]

# Last example is the signed degree-two-null four-point functional.
w0 = examples[-1][0]
b0 = [Rational(1) for _ in w0]
for i, t in enumerate(w0):
    for j, u in enumerate(w0):
        if i != j:
            b0[i] /= t-u
examples[-1] = (w0, b0)

for w_data, b_data in examples:
    n = len(w_data)
    w,b = Matrix(w_data), Matrix(1,n,b_data)
    one = Matrix([1]*n)
    square = lambda x: x.multiply_elementwise(x)
    assert all((b*x)[0]==0 for x in [one,w,square(w)])
    j = next(i for i in range(1,n) if w[i]!=w[0])
    k = max((i for i in range(n) if b[i]!=0), default=-1)
    S = eye(n)
    if k>=j:
        assert k>j
        nu = Rational(-7,3)
        S[k, :] = b/nu + eye(n)[0, :]
        scores = Matrix(1,n,[0]*n)
        scores[0],scores[k] = -nu,nu
        assert scores*S == b and S[k,k] != 0
    else:
        scores=b
    w_s = S*w
    U = eye(n)
    for l in range(j+1,n):
        if w_s[l]!=w_s[0]:
            assert scores[l]==0
            c = (w_s[0]-w_s[l])/(w_s[j]-w_s[0])
            U[l,j] += c
            U[l,0] -= c
    S = U*S
    assert S.det()!=0 and S*one==one and scores*S==b
    assert set(S*w)=={w[0],w[j]}
    assert all((scores*x)[0]==0 for x in [one,S*w,square(S*w)])
    assert (scores*(square(S*w)-S*square(w)))[0]==0
print("two-amplitude normalization: all four exact signed cases")
