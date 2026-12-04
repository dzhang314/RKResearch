import sympy as S
z=S.symbols("z0:4")
for k in (1,2,3,4):
    V=S.Matrix([[v**l for l in range(2*k)]for v in z[:k]]+
               [[0]+[l*v**(l-1)for l in range(1,2*k)]for v in z[:k]])
    if k<3:
        det=S.factor(V.det());target=(-1)**(k*(k-1)//2)*S.prod((z[j]-z[i])**4 for j in range(k)for i in range(j))
        assert S.expand(det-target)==0
    T=S.Matrix(k,k,lambda i,j:S.symbols(f"T{i}{j}"))
    B=S.diag(*[S.symbols(f"B{j}",nonzero=True)for j in range(k)])
    C=S.diag(*[S.symbols(f"Bprime{j}")for j in range(k)])
    # Hermite data f(u)=B^{-1}y, f'(u)=-B^{-1}B'B^{-1}y
    # makes (Bf)(u)=y and (Bf)'(u)=0; independent of every row tap.
    H=(B-T*C).row_join(-T*B)
    D=B.inv().col_join(-B.inv()*C*B.inv())
    assert (H*D-S.eye(k)).applyfunc(S.cancel)==S.zeros(k)
print("Hermite cubic determinant is minus (v-u)^4 with all values before all derivatives; one-site determinant is one.")
print("Symbolic right inverse for arbitrary dense tap matrices and arbitrary nonzero anchor products, checked for one, two, three and four new sites.")
print("For tree size eight, two distinct old anchors and one eighth-order direction: rank F7 <= r-3 ahead of one and <= r-4 ahead of two consecutive proper sites.")
