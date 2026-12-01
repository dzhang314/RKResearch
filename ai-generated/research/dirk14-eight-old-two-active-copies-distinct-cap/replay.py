"""True fifth-off elimination at the fixed four-off active-double-copy head."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from flint import fmpq as Q
from arithmetic import K,E,Z,O,MODULUS

PRE=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-seven-scalar"
sp=spec_from_file_location("seven",PRE/"replay.py")
seven=module_from_spec(sp);sp.loader.exec_module(seven)
base=seven.base

def exact_quotient(f,g):
    q,r=divmod(f,g)
    assert not r
    return q

def frame():
    z=K([0,1])
    x,y=2*O/3,2*O/5
    w=seven.site(z,O)
    F=base.Frame(Z,O)
    X,rows,S,p,c,t4,t5,r0,r1,e0=F.three(x,y,z)
    T=[Z]*3+[c,F.interp([x,y],t4,w),F.interp([x,y,z],t5,w)]
    Aw,sw,pw=F.row([x,y,z,w],T)
    X.append(w);rows.append(Aw);S.append(sw)
    for i,u in enumerate(X):
        for v in X[:i]:assert u-v
    for q in [*p,pw,*S[1:]]:assert q
    for i in range(3,7):
        a,v,h=rows[i],X[i],S[i]
        T=[Z]*3+[c,F.interp([x,y],t4,v),F.interp([x,y,z],t5,v)]
        for j in range(6):assert F.defj(a,X[:i+1],j)==h*T[j]
        assert F.dot(a,S)==h*F.interp([x,y],r0,v)
        assert F.dot(a,[s*t for s,t in zip(S,X)])==h*F.interp([x,y,z],r1,v)
    print("The frozen four off rows pay all six actual scalars and both marks in the cubic quotient.")
    return F,X,S,c,t4,t5,r0,r1

def cap():
    F,X,S,c,t4,t5,r0,r1=frame()
    V=E([0,1])
    ts=[E()]*3+[E(c),F.interp(X[3:5],t4,V),F.interp(X[3:6],t5,V)]
    r=F.interp(X[3:5],r0,V);u=F.interp(X[3:6],r1,V)
    xs=[Z,*X[3:]];ss=[Z,*S[3:]]
    H=F.interp(xs,ss,V);C=E(F.hull(xs))
    l=F.ev(F.line,V)
    la,lb=l/F.ha,(1-l)/F.hb
    def cost(p):
        return F.dot(p.p,ts)-la*p(O)-lb*p(F.R)
    e=H.prim();f=cost(H)+la*S[1]+lb*S[2]-r
    g=(V*H).prim();k=cost(V*H)+la*S[1]+lb*F.R*S[2]-u
    p=C.prim();q=cost(C)
    b0=g-V*e;b1=k-V*f
    M=C*(e*b1-f*b0)*b1+(-b0-H*b1)*(p*b1-q*b0)
    c0=exact_quotient(e+H*f,C)
    L=exact_quotient(b0+H*b1,C)
    R=exact_quotient(p+H*q,C)
    residual=c0*b1*b1-L*(f+R)*b1+L*L*q
    assert c0.degree()<=0 and L.degree()<=1 and R.degree()<=1
    assert not M-C*C*residual
    assert not divmod(residual,V*V)[1]
    print("Exact saturated identity: after C^2 and v^2 only degree two remains, with no division by the height pivot.")
    a=residual.p[-1]
    assert not residual-V*V*(V-X[-1])*(V-X[-1])*a
    z=base.bisect(MODULUS,Q(73,100),Q(74,100),420)
    assert a.ball(z)>4 and a.ball(z)<5
    print("At the fixed literal head the saturated quadratic is a strictly positive constant times (v-w)^2.")
    print("All separated fifth off rows are excluded, including the singular height-pivot case; no moving-head or full-width claim.")

if __name__=='__main__':
    seven.exact()
    cap()
