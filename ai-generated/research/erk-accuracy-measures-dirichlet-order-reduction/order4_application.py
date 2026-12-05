"""Order-four special case: a simple application-specific infimum, and the precision penalty for pursuing it."""
from dirichlet import *
def stress(t):
    A=[[],[t],[Q(1,2)-1/(8*t),1/(8*t)],[1/(2*t)-1,-1/(2*t),2]]
    return table(A,[Q(1,6),0,Q(2,3),Q(1,6)])
def generic(x,y):
    d=3-4*x-4*y+6*x*y
    b2=(2*y-1)/(12*x*(y-x)*(1-x));b3=(1-2*x)/(12*y*(y-x)*(1-y));b4=d/(12*(1-x)*(1-y))
    k=y*(y-x)/(2*(1-2*x));l=(1-x)*(3-4*y)/(2*d)
    a43=b3*(1-y)/b4;a42=(l-a43*y)/x
    return table([[],[x],[y-k/x,k/x],[1-a42-a43,a42,a43]],[1-b2-b3-b4,b2,b3,b4])
def rmstable(tab,q,output_prec,n=16,T=Q(1,16),scale_den=1):
    with G.context(precision=q):
        A0,b0=tab;A=tuple(tuple(Q(G.mpfr(a)) for a in row) for row in A0);b=tuple(Q(G.mpfr(a)) for a in b0)
    with G.context(precision=output_prec):
        A=tuple(tuple(G.mpfr(a) for a in r) for r in A);b=tuple(G.mpfr(a) for a in b)
        h=G.mpfr(Q(1,4*n*n));m=int(T/h);C=[sum(r,G.mpfr(0)) for r in A];y=[G.mpfr(0)]*(n-1);T=G.mpfr(T)
        def rhs(t,v):
            a=[t*t/(2*scale_den)]+v+[t*t/(2*scale_den)];return [n*n*(a[i]-2*a[i+1]+a[i+2])+t/scale_den for i in range(n-1)]
        for j in range(m):
            t=h*j;K=[]
            def st(row):
                # Sum in direct Butcher order, then multiply once by h.
                return [v+h*sum((c*k[i] for c,k in zip(row,K) if c),G.mpfr(0)) for i,v in enumerate(y)]
            for ci,row in zip(C,A):K.append(rhs(t+h*ci,st(row)))
            y=st(b)
        return tuple(y)
def rms(u,v):
    with G.context(precision=232):return G.sqrt(sum((x-y)**2 for x,y in zip(u,v))/len(v))
def safef(x):
    if not G.is_finite(x):return str(x)
    if x and abs(G.log10(abs(x)))>300:return str(x)
    return float(x)
def main():
    cases={'classical-RK4':table([[],[Q(1,2)],[0,Q(1,2)],[0,0,1]],[Q(1,6),Q(1,3),Q(1,3),Q(1,6)]),
           'three-eighths':table([[],[Q(1,3)],[Q(-1,3),1],[1,-1,1]],[Q(1,8),Q(3,8),Q(3,8),Q(1,8)])}
    opt={'lex':('0.35009596667865874795958976389279334','0.58386682286289249540256962927794127'),
         'rel-lex':('0.3586867818022830214912353','0.6345598564255149711288897'),
         'rel-L1':('0.3995229147526346658620463582758093457','3/5'),
         'rel-L2':('0.3769265557839360553876027437634108029','0.5911475664616956215203439226482669143'),
         'L1':('0.371615106010775203188393649746379358247876687867','3/5'),'L2':('0.35773938590375365586768688835098908','0.59148955379436275580562659432400437')}
    for key,(x,y) in opt.items():cases['near-'+key]=generic(Q(x),Q(y))
    for e in (1,2,3,5,7,9,11,13,16,20,24,32,40,56):cases['t=2^-'+str(e)]=stress(Q(1,2**e))
    # Symbolic verification over the whole stress family; not fitted from a grid of clocks.
    K,t=field('t',QQ);kq=lambda n,d=1:K(n)/K(d)
    from types import FunctionType
    sy=FunctionType(stress.__code__,dict(Q=kq,table=lambda A,b:(A,b)))(t);rr,hh=funcs(*sy)
    assert rr==[kq(1,math.factorial(j)) for j in range(5)] and hh==[0,0,0,-t/48,0]
    AA,bb=sy;cc=list(map(sum,AA));AX=lambda z:[sum(a*x for a,x in zip(r,z)) for r in AA]
    BW=lambda z:sum(a*x for a,x in zip(bb,z))
    ac=AX(cc);c2=[x*x for x in cc]
    assert [sum(bb),BW(cc),BW(c2),BW(ac),BW([x**3 for x in cc]),BW([x*y for x,y in zip(cc,ac)]),BW(AX(c2)),BW(AX(ac))]==[kq(1,j) for j in (1,2,3,6,4,8,12,24)]
    out={};mx=0
    for name,tab in cases.items():
        A,b=tab;x=sum(A[1]);sc=analyze(dict(tab=tab,p=4,family=name,group='paired'))
        r,H=funcs(A,b);assert r==[Q(1,math.factorial(j)) for j in range(5)] and H==[0,0,0,-x/48,0]
        subsets={}
        for den in (1,3):
            with G.context(precision=232): true=(G.mpfr(Q(1,512*den)),)*15
            truth=spec(16,1,r,H)[2]/den;hi=rmstable(tab,232,232,scale_den=den);assert abs(float(rms(hi,true))/truth-1)<3e-13
            vals={}
            for q in (11,24,53):
                qq=rmstable(tab,q,232,scale_den=den);native=rmstable(tab,q,q,scale_den=den)
                vals[str(q)]=[safef(rms(qq,hi)),safef(rms(native,qq)),safef(rms(native,true))]
            subsets[den]=dict(trunc=truth,quad_compare=vals)
        out[name]=dict(c2=str(x),peak_abs_a=str(max(abs(v) for row in A for v in row)),treeL2=sc['treeL2'],**subsets[1],one_third_boundary_amplitude=subsets[3])
    obj=dict(h='1/1024',T='1/16',intervals=16,all_order_four_exact_cases=len(out),near_optimal_clock_sources=opt,
             precision_schema=['coefficient quantization: rounded tableau in 232-bit vs 232-bit oracle','arithmetic: q-bit solve vs 232-bit solve of SAME rounded tableau','total vs physical exact g(T)'],methods=out)
    (B/'order4-precision.json').write_text(json.dumps(obj,indent=1,sort_keys=True,allow_nan=False)+'\n')
    for n in ('classical-RK4','three-eighths','near-lex','near-L1','near-L2','t=2^-5','t=2^-13','t=2^-24','t=2^-40','t=2^-56'):
        r=out[n];print(n,'exact',r['trunc'],'total',*[v[-1] for v in r['quad_compare'].values()])
if __name__=='__main__':main()
