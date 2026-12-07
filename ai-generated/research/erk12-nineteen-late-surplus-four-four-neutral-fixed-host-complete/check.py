"""Transfer the pinned first11 finite inlet enumeration to first10's exact scalar marker."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from pathlib import Path

base = (Path(__file__).resolve().parent.parent /
        "erk12-nineteen-late-surplus-four-four-neutral-fixed-host-eleventh-host-repeat-complete" /
        "check.py")
source = base.read_text()
start = source.index("    def check_rows(")
stop = source.index("    def pmul(a,b):", start)
assert source[start:stop].count("def check_rows(") == 1
# Replace only the terminal row-check function. All fixed/parameter root
# enumerations, exact divisions, unit guards and chronology counts are shared.
marker = """    def check_rows(f,s,r,theta,x,y,z,PS,PK,V,J,Fhull,DD,Q0,QL,mu,which,r2=None,duplicate=False):
        K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
        pQ=Q([int(c) for c in P])
        DC=(Xf-r)*(Xf-r2) if which==3 else (Xf-s)*(Xf-r)
        H5=(Xf-K)*DC*(Xf-x)*(Xf-y)
        B1=b0+b1/theta
        Zt=(I[2]-K*I[1])/(theta*(theta-K))
        Htheta=pQ(theta)-PS*(theta/s)**2*(2-theta/s)
        if Htheta==0:return 'zguard'
        Bt=Zt/Htheta
        O=ip(H5)-B1*H5[0]-Bt*H5(theta)
        return 'origin-nonzero' if O!=0 else 'origin-zero'
"""
source = source[:start] + marker + source[stop:]
for count in (640, 320, 480):
    old = "{'row10-inconsistent':" + str(count) + "}"
    new = "{'origin-nonzero':" + str(count) + "}"
    assert source.count(old) == 1
    source = source.replace(old, new)
exec(compile(source, str(base) + ":first10-scalar-marker", "exec"), {"__name__": "__main__"})
