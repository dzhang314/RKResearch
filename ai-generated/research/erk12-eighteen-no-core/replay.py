"""Integer coefficient receipt. Nothing is fit numerically."""
def add(f, g):
    return [a+b for a,b in zip(f+[0]*(len(g)-len(f)),
                               g+[0]*(len(f)-len(g)))]

def scale(a, f):
    return [a*x for x in f]

def mul(f, g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h

def sub(f,g):
    return add(f,scale(-1,g))

def det(mat):
    (a,b,c),(d,e,f),(g,h,i)=mat
    return add(sub(mul(a,sub(mul(e,i),mul(f,h))),
                   mul(b,sub(mul(d,i),mul(f,g)))),
               mul(c,sub(mul(d,h),mul(e,g))))

Q=[36,-200,435,-420,150]
rows=[
    [[0]*(j+2)+[60//(j+2)] for j in range(3)],
    [[60//(j+3),-60//(j+2)] for j in range(3)],
    [[60//(j+4),-60//(j+3)] for j in range(3)],
]
assert det(rows)==[0,0]+scale(5,Q)
z=[-7,10]
v=sub(mul(z,z),[5])
q=sub(scale(9,z),[13])
assert add(add(scale(27,mul(v,v)),scale(2,mul(q,q))),[976])==scale(1800,Q)
print("exact three-moment determinant and strictly positive quartic decomposition")
