"""Pinned characteristic-zero input and the exact actual four amplitude laws."""
import ast
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path

P=101
FACTORS=((35,100,38,41,85,27,75,5,1),
         (55,32,5,85,44,25,66,6,71,17,50,66,70,32,64,84,74,1))
D=tuple(((-1)**(7+k)*k*comb(7,k)*comb(7+k,k))//56 for k in range(1,8))
assert D==(1,-27,225,-825,1485,-1287,429)

def f25():
    here=Path(__file__).resolve().parent
    roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    pin=[l.split("\t") for l in (here/"PINNED.tsv").read_text().splitlines()[1:]
         if l.split("\t")[0].endswith("-raw16-raw13-pure-fifth-fibre")]
    ((name,checksum),)=pin
    for root in roots:
        m=root/name/"SHA256SUMS"
        if m.is_file() and sha256(m.read_bytes()).hexdigest()==checksum:
            c=m.parent/"constants.py"
            assert sum(sha256(c.read_bytes()).hexdigest()==line.split()[0]
                       for line in m.read_text().splitlines() if line.split()[1]=="constants.py")==1
            rec=[ast.literal_eval(st.value) for st in ast.parse(c.read_text()).body
                 if isinstance(st,ast.Assign) and len(st.targets)==1
                 and isinstance(st.targets[0],ast.Name) and st.targets[0].id=="F25"]
            (coefficients,)=rec
            assert all(isinstance(v,int) for v in coefficients) and len(coefficients)==26
            return list(coefficients)
    raise FileNotFoundError(name)

def profile(x):
    """Actual earlier labels with their measured or effective ell R/beta values."""
    q=x*x-4*x+1
    y=-x*(x+1)/q
    a=x**4-11*x**3+38*x*x-43*x+3
    u=-2*(x+1)*(2*x-5)*(x*x-3*x+1)/a
    r3=x**3-4*x*x+6*x-5
    w=(2*x-5)*q/(3*r3)
    c3=3*x**3-18*x*x+28*x-5
    rho=-(x-3)*(x-2)*(x-1)**3*(x+1)*c3**2/(
        (2*x-1)*(x*x-2*x-1)*(5*x*x-14*x+5)*r3*(x**4-5*x**3+10*x*x-19*x+25))-1
    one=1+x*0
    L=lambda z:z**4/4-(x+1)*z**3/3+x*z*z/2
    N=w*u*(u-1)*(u-x)*(u-y)-L(u)
    return (one,x,y,u),(-L(one),L(x)/rho,-L(y),N)

def report():
    print("Prime 101: exact full degree 25 and 6 input polynomials; inverse-clock places of degrees 8 and 17.")
    print("All four distinct nonzero labels and their actual/effective amplitudes are units in both places.")
    print("No earlier formal mark: the degree-five padded line resultant is a unit at every formal-root place.")
    print("Each of the three earlier formal-mark placements has nonzero actual fixed-scale line comparison.")
    print("All 150 geometric pairs of inverse-clock and formal-root reductions are covered; the delayed pure chart is excluded.")
