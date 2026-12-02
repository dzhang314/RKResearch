"""Fixed two-advance numerator root and late honest gates."""
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location("packed_donors",source)
A=module_from_spec(spec)
spec.loader.exec_module(A)


def check(prime,expected):
    roots,card,f,U=A.fixed(prime)
    j={a:A.J(A.divlin(A.F,a)) for a in roots}
    vals,leads,sep,contact,affine=[],[],[],[],[]
    for x,theta in permutations(roots,2):
        sites=[a for a in roots if a!=x]
        others=[a for a in sites if a!=theta]
        jt=A.J(card[theta])
        V={a:A.unit(A.ev(jt,a)-f[a]*A.ev(jt,x)/f[x],prime) for a in sites}
        vals.extend(A.md(v,prime) for v in V.values())
        w={a:U(x,a)/A.unit(V[a]*prod(a-b for b in others if a!=b),prime)
           for a in others}
        lead=A.unit(sum(w.values()),prime)
        leads.append(A.md(lead,prime))
        mu=sum(a*w[a] for a in others)/lead
        sep.extend(A.md(A.unit(mu-a,prime),prime) for a in sites)
        dots={k:A.ev(A.interp(sites,[V[a]*(A.ev(j[a],k)/f[k]-A.ev(j[a],x)/f[x])
                                     /A.unit(a*(a-x),prime) for a in sites],prime),mu)
              for k in sites}
        contact.extend(A.md(A.unit(v,prime),prime) for v in dots.values())
        H={k:f[k]*(mu-k)*dots[k]/V[k] for k in sites}
        a,b,c,d=sites
        # Affineness would force this necessary divided difference to vanish.
        affine.append(A.md(A.unit((b-a)*H[c]-(c-a)*H[b]+(c-b)*H[a],prime),prime))
    assert tuple(map(len,(vals,leads,sep,contact,affine)))==(80,20,80,80,20)
    assert tuple(prod(v)%prime for v in (vals,leads,sep,contact,affine))==expected
    print(f"20 fixed two-advance root and original last-rough gates: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for p,expected in ((479,(213,320,222,41,440)),
                       (1013,(779,24,414,864,848)),
                       (1549,(1145,617,1052,1524,420))):
        check(p,expected)
