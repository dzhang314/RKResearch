"""Literal grade-five proof after the actual seventh amplitude is nonintegral."""
from grade5 import Field,roots2,rank as pure_rank,solve,hC,efloat
from cubic_base import Q,L3,L4
from collections import Counter
from itertools import product

def pole_grade5(gv,Qh,K,p,v,w,h6,L0,L1,DS):
    if Qh.degree()!=2:return Counter({'unresolved head degree':1})
    D=Qh[1]**2-4*Qh[2]*Qh[0]
    if D==0:return Counter({'unresolved head collision':1})
    B=Field(K,[D])
    a,b=roots2(Qh,B)
    t=K(1)/2
    assert t.is_square()
    t=t.sqrt()
    G=B(gv);U=B(w)/G;Y6=B(v)/G;h6=B(h6)
    if h6==hC(Y6):return Counter({'unresolved sixth deviation':1})
    l0,l1,ds=map(B,(L0,L1,DS))
    if ds==0:return Counter({'unresolved fourth pivot':1})
    hlead=(l0+l1*U)/(4*ds)
    leadA,leadTau=1-hlead,2*U-hlead
    def prep(Cs):
        return [K(int(Q(v).numerator)*pow(int(Q(v).denominator),-1,p)%p) for v in Cs]
    L3s,L4s=map(prep,(L3,L4))
    l3=lambda y:efloat(L3s,G*y,B)
    l4=lambda y:efloat(L4s,G*y,B)
    l5=lambda y:(G*y-B(1)/2)*l4(y)-B(4)/63*l3(y)
    report=Counter()
    for t0,(q,r) in product((B(t),B(-t)),((a,b),(b,a))):
        Y=[B(1),2+2*t0,2-2*t0,q/G,r/G,Y6]
        if any(a==b for i,a in enumerate(Y[1:]) for b in Y[i+2:]):
            report['unresolved early physical coincidence']+=1;continue
        hh=[B(0),*map(hC,Y[1:5]),h6]
        ell3,ell4,ell5=[[f(v) for v in Y] for f in (l3,l4,l5)]
        tilt=[B(0)]+[(l4(v)-(l0+l1*v)*a)/(4*ds) for v,a in zip(Y[1:],hh[1:])]
        Ah=[a+d for a,d in zip(hh,tilt)]
        tau=[B(3)/4]+[2*v*a+d for v,a,d in zip(Y[1:],hh[1:],tilt[1:])]
        MAT=[[B(1)]+[B(0)]*5]
        flag=None
        for i in range(1,6):
            v,h=Y[i],hh[i];n=i-1
            mom=[v-1-2*h,v*v/2-v-2*h,v**3/3-v*v-4*h/3,
                 tau[i]+v**4/4-v**3-2*h,Ah[i]-h]
            rows=[[a**j for a in Y[1:i]] for j in range(4)]+[hh[1:i]]
            tap=solve(rows[:n],mom[:n])
            if tap is None:flag='unresolved early row rank';break
            if any(sum((a*b for a,b in zip(row,tap)),B(0))!=z for row,z in zip(rows,mom)):
                flag='excluded by actual earlier paid row';break
            MAT.append([2*h]+tap+[B(1)]+[B(0)]*(5-i))
        if flag is not None:report[flag]+=1;continue
        # Row seven is tested after exact nonzero scalar τ = 1/h7.
        # Here τ reduces to zero.  Its leading diagonal contributions to
        # the action on a pole column are retained separately.
        M7=[[a**j for a in Y[1:]] for j in range(4)]+[hh[1:]]
        m7=list(map(B,(-2,-2)))+[-B(4)/3,leadTau-2,-hlead]
        co=solve(M7,m7)
        if co is None:
            report['unresolved scaled seventh row rank']+=1;continue
        row7=[B(2)]+co
        def action(h,lead):
            early=[sum((a*b for a,b in zip(row,h)),B(0)) for row in MAT]
            return early[1:]+[sum((a*b for a,b in zip(row7,h)),B(0))+lead]
        Ch=[a*b for a,b in zip(Y,hh)]; C2h=[a*b for a,b in zip(Y,Ch)]
        out=[
            hh[1:]+[B(1)],Ch[1:]+[U],C2h[1:]+[U*U],
            ell3[1:]+[B(0)],ell4[1:]+[B(0)],ell5[1:]+[B(0)],
            action(ell4,B(0)),action(Ch,U),action(Ah,leadA),action(tau,leadTau),
        ]
        rr=pure_rank(list(map(list,zip(*out))))
        if rr>5:report['excluded by pole-scaled actual F5 rank']+=1
        else:report['unresolved pole-scaled F5 rank']+=1
    return report
