"""Adversarial identities and rescaling/permutation replay of all accepted cases."""
import itertools,json,gzip,signal
from pathlib import Path
import exp_census as E
from exp_census import sp
def changed(x,f):
    d=len(f);p=list(reversed(range(d)));q=tuple(sp.Rational((j%3)+1,1+(j%2))*(-1 if j%3==1 else 1) for j in range(d));c=sp.Rational(3,2)
    repl={x[old]:x[j]/q[j] for j,old in enumerate(p)};repl[x[-1]]=x[-1]/c
    return [q[j]*f[old].xreplace(repl)/c for j,old in enumerate(p)]
def controls():
    u,v,t=sp.symbols('u v t');x=(u,v,t);c=sp.Rational(3,5)
    def sig(f):return E.symbolic(x,f)[0]
    # Nontrivial representations of identical functions, not just permuted indices.
    assert sig((sp.sin(u+v),sp.exp(t+u)))==sig((sp.sin(u)*sp.cos(v)+sp.cos(u)*sp.sin(v),sp.exp(t)*sp.exp(u)))
    assert sig((sp.tanh(u+c),sp.exp(u-v)))==sig(((sp.exp(2*u+2*c)-1)/(sp.exp(2*u+2*c)+1),sp.exp(u)/sp.exp(v)))
    assert sig((sp.sin(u+sp.pi/2),sp.cos(t+u)))==sig((sp.cos(u),sp.cos(t)*sp.cos(u)-sp.sin(t)*sp.sin(u)))
    try:sig((sp.sin(u)**2+sp.cos(u)**2,v))
    except E.C.Unresolved:pass
    else:raise AssertionError('rational cancellation must not create new analytic credit')
    assert sig((sp.exp(u),v))!=sig((sp.sin(u),v))
    assert sig((sp.exp(u)+v,u))!=sig((sp.exp(u),u))
    assert sig((sp.sin(u),sp.sin(v)))==sig(tuple(changed(x,(sp.sin(u),sp.sin(v)))))
    assert sig(((u**2-2)/(u-sp.sqrt(2))+sp.sin(v),sp.exp(t)))==sig((u+sp.sqrt(2)+sp.sin(v),sp.exp(t)))
    assert sig(((sp.sin(u)**2-1)/(sp.sin(u)-1),sp.exp(t)))==sig((1+sp.sin(u),sp.exp(t)))
    return 9
def main():
    d=E.C.readj(E.a.out);r,g=E.inputs();rows={(z['study'],z['id']):z for z in r};a=[]
    for grp,vals in d['attempts'].items():
        z=vals[-1]
        if z[2]!='accepted':continue
        x,f=g(rows[z[0],z[1]])
        signal.signal(signal.SIGALRM,E.watchdog);signal.alarm(25)
        try:
            h,s,num=E.symbolic(x,changed(x,f));assert h==z[3],(grp,h,z[3]);a.append([grp,h,num])
        finally:signal.alarm(0)
    assert len(a)==d['accepted_groups']
    out={'coordinate_replay_count':len(a),'adversarial_controls':controls(),'max_numeric_relative_error_all_reparametrizations':max(n for _,_,n in a),'checked':a}
    print({k:z for k,z in out.items() if k!='checked'});Path(E.a.out).with_name('analytic-audit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
