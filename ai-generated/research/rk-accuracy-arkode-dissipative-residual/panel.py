import json,itertools,sys,subprocess
import numpy as np
from scipy.linalg import solve_banded
N=64
def norm(x):return float(np.linalg.norm(x))
def directstep(J,A,b,h,y):
    g=A[0,0]; D=np.eye(N)-h*g*J
    ab=np.zeros((3,N));ab[0,1:]=np.diag(D,1);ab[1,:]=np.diag(D);ab[2,:-1]=np.diag(D,-1)
    F=[]
    for i in range(len(b)):
        Y=solve_banded((1,1),ab,y+h*sum((A[i,j]*F[j] for j in range(i)),start=np.zeros(N)))
        F.append(J@Y)
    return y+h*b@np.array(F)
def gain(A,b,mode,stiff):
    s=len(b);g=A[0,0];L=A/g-np.eye(s)
    th=np.linspace(0,2*np.pi,8193); r=(1+np.exp(1j*th))/2;x=r-1
    q=np.zeros((len(th),s),complex)
    if mode==0 and stiff: v=np.eye(s)[-1]; scale=1.
    else: v=b.copy();scale=1/g
    slope=0.
    for k in range(s):
        if mode==0 and not stiff:
            q+=scale*x[:,None]**(k+1)*v[None,:]
            slope+=scale*(k+1)/2*norm(v)
        else:
            q+=scale*r[:,None]*x[:,None]**k*v[None,:]
            slope+=scale*(k+1)/2*norm(v)
        v=v@L
    return float(np.max(np.linalg.norm(q,axis=1))+np.pi/(len(th)-1)*slope)
def run(exe,method,mode,h,adv,profile,tol,maxl=12):
    r=subprocess.run([exe,str(method),str(mode),str(h),str(adv),str(profile),str(tol),str(maxl)],capture_output=True,text=True)
    key=dict(method=method,mode=mode,h=h,adv=adv,profile=profile,tol=tol,maxl=maxl)
    if r.returncode: return dict(**key,ok=False,reason=r.stderr[-300:])
    lines=r.stdout.splitlines(); s,nrhs,nlin,t,hl=lines[0].split();s,nrhs,nlin=int(s),int(nrhs),int(nlin);t,hl=float(t),float(hl)
    a=np.array([np.fromstring(x,sep=' ') for x in lines[1:1+s]])
    b,c,ts,y,actual=[np.fromstring(x,sep=' ') for x in lines[1+s:6+s]]
    Y=np.array([np.fromstring(x,sep=' ') for x in lines[6+s:6+2*s]])
    assert abs(hl-h)<=1e-13*max(1,h) and np.max(np.abs(ts-h*c))<1e-12
    J=np.diag(np.repeat(-(2+adv),N))+np.diag(np.repeat(1+adv,N-1),-1)+np.diag(np.ones(N-1),1)
    g=a[0,0];Nstage=a/g-np.eye(s); R=np.linalg.inv(np.eye(N)-h*g*J);X=R-np.eye(N)
    F=[];D=[]
    for i in range(s):
        pref=y+h*sum((a[i,j]*F[j] for j in range(i)),start=np.zeros(N))
        Jy=J@Y[i];d=Y[i]-pref-h*g*Jy;D.append(d)
        F.append(Jy if mode==0 else (Y[i]-pref)/(h*g))
    D=np.asarray(D)
    stiff=np.array_equal(a[-1],b)
    reconstructed=Y[-1] if stiff else y+h*b@np.asarray(F)
    reference=directstep(J,a,b,h,y)
    v=(np.eye(s)[-1] if stiff and mode==0 else b/g).copy()
    predicted=np.zeros(N)
    for k in range(s):
        op=np.linalg.matrix_power(X,k+1) if mode==0 and not stiff else R@np.linalg.matrix_power(X,k)
        predicted+=op@(v@D)
        v=v@Nstage
    error=norm(actual-reference); nn=norm(y)
    return dict(**key,ok=True,stiff=bool(stiff),nrhs=nrhs,nlin=nlin,actual=error/nn,bound=gain(a,b,mode,stiff)*norm(D)/nn,residual=norm(D)/nn,
      output_arithmetic=norm(actual-reconstructed)/nn,transfer_gap=norm(reconstructed-reference-predicted)/nn)
def summary(rows):
    ok=[r for r in rows if r['ok']]
    result=dict(cells=len(rows),accepted=len(ok),failures=len(rows)-len(ok),max_output_gap=max(r['output_arithmetic'] for r in ok),max_transfer_gap=max(r['transfer_gap'] for r in ok))
    for method,mode in itertools.product(range(2),repeat=2):
        a=[r for r in ok if r['method']==method and r['mode']==mode]
        b=[r for r in a if r['actual']>1e-10]
        result[f'method{method}_mode{mode}']=dict(accepted=len(a),meaningful=len(b),median_ratio=float(np.median([r['bound']/r['actual'] for r in b])) if b else None,
          violations=sum(r['actual']>r['bound']+1e-11 for r in a),median_rhs=float(np.median([r['nrhs'] for r in a])),median_lin=float(np.median([r['nlin'] for r in a])))
    # Paired fixed error goals, independently choose loosest achieved solve by lexicographic (linear iterations, RHS calls).
    matches=[]
    for m,h,adv,p,target in itertools.product(range(2),[.005,.03,.1,.3],[0.,10.,30.],[0,1],[1e-4,1e-6,1e-8]):
        candidates=[[r for r in ok if (r['method'],r['mode'],r['h'],r['adv'],r['profile'])==(m,mode,h,adv,p) and r['actual']<=target] for mode in [0,1]]
        if all(candidates):
            u,v=[min(c,key=lambda r:(r['nlin'],r['nrhs'],r['actual'])) for c in candidates]
            matches.append((m,u,v))
    result['matched']={}
    for m in range(2):
        pairs=[(u,v) for j,u,v in matches if m==j]
        result['matched'][m]=dict(n=len(pairs),
          lin_less_equal_more=[sum((u['nlin']>v['nlin'],u['nlin']==v['nlin'],u['nlin']<v['nlin'])[k] for u,v in pairs) for k in range(3)],
          rhs_less_equal_more=[sum((u['nrhs']>v['nrhs'],u['nrhs']==v['nrhs'],u['nrhs']<v['nrhs'])[k] for u,v in pairs) for k in range(3)])
    return result
if __name__=='__main__':
    exe=sys.argv[1] if len(sys.argv)>1 else '/tmp/rk-arkode-native'
    rows=[run(exe,*a) for a in itertools.product(range(2),range(2),[.005,.03,.1,.3],[0.,10.,30.],[0,1],[1e-2,1e-4,1e-6,1e-8,1e-10])]
    stats=summary(rows);print(json.dumps(stats,indent=2))
    if len(sys.argv)>2:
        with open(sys.argv[2],'w') as f:json.dump(dict(summary=stats,rows=rows),f,indent=2)
