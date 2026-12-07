// Standard-library exact verification of the small reciprocal-moment ledger.
// No external packages, no numerical approximations. Run with node.
function verifyReciprocalMoments() {
  const started=Date.now(), checks=[];
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denom");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]}
  const Q={z:rat(0),o:rat(1),c:rat,
    add:(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),
    neg:a=>[-a[0],a[1]],mul:(a,b)=>rat(a[0]*b[0],a[1]*b[1]),
    inv:a=>rat(a[1],a[0]),eq:(a,b)=>a[0]===b[0]&&a[1]===b[1],
    show:a=>a[1]===1n?String(a[0]):String(a[0])+"/"+String(a[1])};
  function ops(R){
    const add=(...xs)=>xs.reduce(R.add,R.z), mul=(...xs)=>xs.reduce(R.mul,R.o);
    const sub=(a,b)=>R.add(a,R.neg(b)), div=(a,b)=>R.mul(a,R.inv(b));
    function pow(a,n){let z=R.o;while(n){if(n%2)z=R.mul(z,a);a=R.mul(a,a);n=Math.floor(n/2)}return z}
    return {add,mul,sub,div,pow,neg:R.neg,c:R.c,zero:a=>R.eq(a,R.z)};
  }
  function polynomials(R) {
    const {add,mul,sub,div,zero}=ops(R);
    function trim(a){a=a.slice();while(a.length&&zero(a[a.length-1]))a.pop();return a}
    const get=(a,i)=>a[i]??R.z;
    const P={z:[],o:[R.o],c:(n,d)=>trim([R.c(n,d)]),v:[R.z,R.o],lift:a=>trim([a]),get,trim,
      add:(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(get(a,i),get(b,i)))),
      neg:a=>trim(a.map(R.neg)),
      mul:(a,b)=>{if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(R.z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=add(r[i+j],mul(a[i],b[j]));return trim(r)},
      eq:(a,b)=>{a=trim(a);b=trim(b);return a.length===b.length&&a.every((x,i)=>R.eq(x,b[i]))},
      show:a=>trim(a).map(R.show)};
    P.divrem=(a,b)=>{a=trim(a);b=trim(b);if(!b.length)throw Error("poly div0");let q=[];while(a.length>=b.length){let d=a.length-b.length,k=div(a[a.length-1],b[b.length-1]);const t=Array(d).fill(R.z).concat([k]);q=P.add(q,t);a=P.add(a,P.neg(P.mul(t,b)))}return [trim(q),a]};
    P.rem=(a,b)=>P.divrem(a,b)[1];
    P.gcd=(a,b)=>{while(b.length){[a,b]=[b,P.rem(a,b)]}return a.length?P.mul(a,[R.inv(a[a.length-1])]):[]};
    return P;
  }
  function quotient(R,mod) {
    const P=polynomials(R), reduce=a=>P.rem(a,mod);
    const A={z:[],o:[R.o],c:(n,d)=>P.c(n,d),lift:a=>P.lift(a),v:reduce(P.v),get:P.get,show:P.show,
      add:(a,b)=>reduce(P.add(a,b)),neg:a=>P.neg(a),mul:(a,b)=>reduce(P.mul(a,b)),eq:P.eq};
    A.inv=f=>{let r0=mod,r1=reduce(f),s0=[],s1=[R.o];while(r1.length){const [q,r]=P.divrem(r0,r1);[r0,r1]=[r1,r];[s0,s1]=[s1,P.add(s0,P.neg(P.mul(q,s1)))]}if(r0.length!==1)throw Error("nonunit "+JSON.stringify(P.show(f)));return reduce(P.mul(s0,[R.inv(r0[0])]))};
    return A;
  }
  function prime(p) {
    const mod=x=>{x=BigInt(x)%p;return x<0n?x+p:x};
    function inverse(a){let r=p,s=mod(a),x=0n,y=1n;while(s){let k=r/s;[r,s]=[s,r-k*s];[x,y]=[y,x-k*y]}if(r!==1n)throw Error("F_p nonunit");return mod(x)}
    return {z:0n,o:1n,c:(n,d=1n)=>mod(mod(n)*inverse(d)),add:(a,b)=>mod(a+b),neg:a=>mod(-a),mul:(a,b)=>mod(a*b),inv:inverse,eq:(a,b)=>mod(a)===mod(b),show:a=>String(mod(a))};
  }
  function check(name,ok,data){if(!ok)throw Error("FAIL "+name+" "+JSON.stringify(data));checks.push(data===undefined?name:{name,data})}
  const factorial=n=>{let m=1n;for(let i=2;i<=n;i++)m*=BigInt(i);return m};
  function moments(R,x) {
    const {add,mul,sub,c}=ops(R);
    const scale=(v,s)=>v.map(a=>mul(a,s));
    const vadd=(u,v)=>Array.from({length:Math.max(u.length,v.length)},(_,i)=>add(u[i]??R.z,v[i]??R.z));
    const vsub=(u,v)=>vadd(u,scale(v,R.neg(R.o)));
    const shift=v=>[R.z,...v];
    const basis=j=>Array(j).fill(R.z).concat([R.o]);
    const read=(l,r,op)=>{let y=R.z;for(let j=0;j<l.length;j++)for(let k=0;k<r.length;k++){const n=j+k+(op==="I"?0:1);if(n>7&&!R.eq(mul(l[j],r[k]),R.z))throw Error("moment budget");let m=c(1,factorial(n+1));if(op==="C")m=mul(c(j+1),m);y=add(y,mul(l[j],r[k],m))}return y};
    const tab=(l0,l1,r0,r1,op)=>[read(l0,r0,op),read(l1,r0,op),read(l0,r1,op),read(l1,r1,op)];
    const det2=m=>sub(mul(m[0],m[3]),mul(m[1],m[2]));
    const polar=(m,n)=>sub(add(mul(m[0],n[3]),mul(n[0],m[3])),add(mul(m[1],n[2]),mul(n[1],m[2])));
    function Z(l0,l1,r0,r1){const m=tab(l0,l1,r0,r1,"I"),n=tab(l0,l1,r0,r1,"E"),k=tab(l0,l1,r0,r1,"C"),t=m.map((a,i)=>sub(mul(x,n[i]),a));return [det2(t),add(R.neg(polar(m,n)),mul(c(2),x,det2(n))),polar(k,t)]}
    const det3=(u,v,w)=>add(mul(u[0],sub(mul(v[1],w[2]),mul(v[2],w[1]))),mul(R.neg(u[1]),sub(mul(v[0],w[2]),mul(v[2],w[0]))),mul(u[2],sub(mul(v[0],w[1]),mul(v[1],w[0]))));
    const cof=C=>C.map((_,i)=>{const d=det3(...C.filter((_,j)=>i!==j));return i%2?R.neg(d):d});
    const S=q=>sub(mul(q[0],q[3]),mul(q[1],q[2]));
    function matrix(a,b,h,rh,rz) {
      const l=[R.o,mul(a,x),mul(b,x,x)],l0=vsub(l,scale(shift(l),x)),le=shift(l),ls=[R.z,R.z,a,mul(c(2),b,x)],r0=vsub(h,scale(shift(h),x));
      const C=[Z(l0,ls,r0,rh),Z(l0,le,r0,rh),Z(l0,ls,r0,rz),Z(l0,le,r0,rz)];
      const q=cof(C);return {C,q,S:S(q),l0,le,ls,r0};
    }
    return {scale,vadd,vsub,shift,basis,read,tab,det2,polar,Z,det3,cof,S,matrix}
  }
  // Compute every constant moment directly from 2x2 tables, unlike the paper's precomputed products.
  const mq=moments(Q,Q.z);
  const ledger=[
    [1,0,1,[-2,1,2],24],[2,0,1,[-15,7,16],360],
    [1,0,2,[-15,7,14],360],[1,0,3,[-9,4,8],720],
    [2,0,2,[-7,3,7],360],[2,0,3,[-224,90,214],40320],
    [1,1,2,[-5,2,4],720],[2,1,2,[-8,3,7],2880],
    [1,1,3,[-8,3,6],2880],[2,1,3,[-63,22,52],60480],
    [1,2,3,[-3,1,2],8640],[2,2,3,[-35,11,26],302400]];
  for(const [i,r,s,v,d] of ledger){const z=mq.Z(mq.basis(0),mq.basis(i),mq.basis(r),mq.basis(s));check("V("+i+","+r+","+s+")",z.every((x,j)=>Q.eq(x,Q.c(v[j],d))),z.map(Q.show))}
  const generic=mq.matrix(Q.o,Q.z,[Q.o],mq.basis(2),mq.basis(1));
  check("generic nonzero Segre",Q.eq(generic.S,Q.c(1,360n**5n*24n)),Q.show(generic.S));
  // Leading factorization over Q[w], a=1. Scaling both alternate e2 columns contributes exactly a^3.
  const P=polynomials(Q), O=ops(P), w=P.v, M=moments(P,P.z);
  const {add,mul,sub,pow,c}=O;
  const half=M.matrix(P.o,P.z,[P.o],[P.z,P.z,mul(c(-6),w),c(6)],M.basis(1));
  const halfFactor=mul(sub(mul(c(2),w),P.o),add(pow(sub(mul(c(56),w),c(28)),2),c(3)));
  const hr=P.divrem(half.S,halfFactor);
  check("half leading factor",hr[1].length===0&&hr[0].length===1&&hr[0][0][0]!==0n,P.show(hr[0]));
  const one=M.matrix(P.o,P.z,[w,P.o],M.basis(2),[c(-1)]);
  const oneFactor=mul(add(mul(c(2),w),P.o),sub(pow(add(mul(c(8),w),c(4)),2),c(5)));
  check("one leading coefficient",P.eq(one.S,mul(c(16n**2n*120n,2880n**6n),oneFactor)),P.show(one.S));
  const zero=M.matrix(P.o,P.z,[mul(c(1,2),pow(w,2)),w,P.o],[P.z,P.z,mul(c(1,2),w),P.o],[c(-1)]);
  const tf=mul(w,add(w,P.o));
  function G(R,t){const o=ops(R);return o.add(o.mul(o.c(44100),o.pow(t,4)),o.mul(o.c(36000),o.pow(t,3)),o.mul(o.c(11490),o.pow(t,2)),o.mul(o.c(1680),t),o.c(94))}
  const A=add(mul(c(3),tf),P.o),B=add(mul(c(5),tf),P.o);
  const Gt=G(P,tf);
  check("zero leading factor",P.eq(zero.S,mul(c(1,518400n*108864000n**2n),A,B,Gt)),P.show(zero.S));
  // Derive the two planar vectors from actual columns and compare polynomial lists.
  const C=zero.C, trans=v=>sub(v[2],mul(c(2),v[1]));
  const DD=M.vsub(M.scale(C[0],trans(C[2])),M.scale(C[2],trans(C[0])));
  const EE=M.vsub(M.scale(C[1],trans(C[2])),M.scale(C[3],trans(C[0])));
  const pc=arr=>arr.map(x=>Q.c(x));
  const PP=pc([-7,-45,-30,180,210]), QQ=pc([1,16,105,270,210]), RR=pc([45,330,720,480]);
  check("zero planar D/E",[[DD[0],PP],[DD[1],P.neg(QQ)],[EE[0],P.neg(RR)],[EE[1],P.neg(PP)]].every(([a,b])=>P.eq(mul(c(108864000),a),b)));
  check("symmetric G",P.eq(add(pow(PP,2),mul(QQ,RR)),Gt));
  // Generic guard identities directly from actual w-polynomials, not specialized samples.
  const kL=mul(c(302400),trans(C[0])), tDen=mul(c(840),add(mul(c(2),w),P.o));
  const etaDen=add(mul(c(1,4),pow(w,3),tDen),kL);
  const delNum=add(mul(c(1,4),pow(w,3),tDen),mul(c(3),kL));
  const Ae=add(mul(c(105),pow(tf,2)),mul(c(45),tf),P.o), Be=mul(c(35),add(mul(c(3),tf),P.o));
  const Hd=add(mul(c(35),pow(tf,2)),mul(c(10),tf),P.o);
  check("eta numerator",P.eq(etaDen,mul(c(4),sub(Ae,mul(w,Be)))));
  check("delta numerator",P.eq(delNum,mul(c(12),Hd)));
  check("eta norm",P.eq(sub(mul(c(4),sub(add(pow(Ae,2),mul(Ae,Be)),mul(tf,pow(Be,2)))),Gt),mul(c(50),pow(A,2),add(mul(c(4),tf),P.o))));
  const f=[mul(c(1,2),pow(w,2)),w,P.o];
  const fvals=[0,1,2,3].map(j=>M.read(M.basis(j),f,"I"));
  const [f0,f1,f2,f3]=fvals;
  const D1=sub(mul(f0,f2),pow(f1,2)),D2=sub(mul(f0,f3),mul(f1,f2));
  const N1=sub(mul(c(2),f0,f2),pow(f1,2)),N2=sub(mul(c(3),f0,f3),mul(f1,f2));
  const Np=add(mul(c(525),pow(tf,4)),mul(c(430),pow(tf,3)),mul(c(130),pow(tf,2)),mul(c(18),tf),P.o);
  const Dp=add(mul(c(1575),pow(tf,4)),mul(c(1515),pow(tf,3)),mul(c(480),pow(tf,2)),mul(c(53),tf),P.o);
  const Dc=mul(c(35),pow(A,2),B);
  check("rear numerator factor",P.eq(add(mul(c(8640),PP,N1),mul(c(8640),RR,N2)),mul(c(72),Np)));
  check("rear denominator factor",P.eq(add(mul(c(-8640),PP,D1),mul(c(-8640),RR,D2)),mul(c(24),sub(Dp,mul(w,Dc)))));
  const A1=add(mul(c(345),pow(tf,2)),mul(c(165),tf),c(19));
  const H1=sub(add(mul(c(240),pow(tf,2)),mul(c(90),tf),c(8)),mul(w,add(mul(c(210),pow(tf,2)),mul(c(150),tf),c(22))));
  check("generic incidence equation 1",P.eq(add(PP,mul(add(P.o,w),RR)),mul(c(2),A1)));
  check("generic incidence equation 2",P.eq(sub(QQ,mul(add(P.o,w),PP)),H1));
  check("generic incidence incompatibility",P.rem(add(mul(c(23),H1),mul(c(30),add(mul(c(2),w),P.o),add(mul(c(19),tf),c(4)))),A1).length===0);
  // Independent modular Euclid on t with exact paper certificate checks.
  const F=prime(1031n), FP=polynomials(F), fp=arr=>FP.trim(arr.map(x=>F.c(x))), ff=ops(FP), T=FP.v;
  const g=G(FP,T),n=fp([1,18,130,430,525]),dp=fp([1,53,480,1515,1575]),dc=fp([35,385,1365,1575]);
  const nd=ff.sub(ff.add(ff.pow(dp,2),ff.mul(dp,dc)),ff.mul(T,ff.pow(dc,2)));
  check("mod1031 G/N gcd",FP.eq(FP.gcd(g,n),FP.o),FP.show(FP.gcd(g,n)));
  check("mod1031 G/NormD gcd",FP.eq(FP.gcd(g,nd),FP.o),FP.show(FP.gcd(g,nd)));
  const h=fp([5,84,285,-60]), q2=fp([402,457,-162]), r3=fp([-23,408,7,423]), q2b=fp([57,151,92]);
  check("N Euclid first",FP.eq(FP.rem(ff.mul(FP.c(48),n),h),q2),FP.show(FP.rem(ff.mul(FP.c(48),n),h)));
  check("N Euclid second",FP.eq(FP.rem(ff.mul(FP.c(162n**2n),h),q2),fp([142,377])));
  const ev=(R,p,x)=>p.slice().reverse().reduce((a,b)=>R.add(R.mul(a,x),b),R.z);
  check("N Euclid final",F.eq(F.mul(F.c(377n**2n),ev(F,q2,F.c(-142,377))),F.c(132)));
  check("NormD Euclid first",FP.eq(FP.rem(nd,g),r3),FP.show(FP.rem(nd,g)));
  const h3=ff.add(ff.mul(FP.c(423),g),ff.mul(FP.c(233),T,r3));
  check("NormD Euclid second",FP.eq(h3,fp([584,77,348,-301]))&&FP.eq(ff.add(ff.mul(FP.c(423),h3),ff.mul(FP.c(301),r3)),ff.mul(FP.c(-2),q2b)));
  check("NormD Euclid third",FP.eq(FP.rem(ff.mul(FP.c(92n**2n),r3),q2b),fp([-136,481])));
  check("NormD Euclid final",F.eq(F.mul(F.c(481n**2n),ev(F,q2b,F.c(136,481))),F.c(343)));
  const hd=fp([1,10,35]);
  check("delta gcd",FP.eq(FP.gcd(g,hd),FP.o)&&FP.eq(FP.rem(ff.mul(FP.c(1225),g),hd),fp([-8900,-1500])));
  // First-order cofactor ledger in exact dual numbers over the appropriate quadratic(s).
  const UQ=quotient(Q,[Q.c(-1),Q.c(-2),Q.o]), U=UQ.v;
  const ou=ops(UQ);
  const a=ou.div(ou.sub(UQ.c(2),ou.mul(UQ.c(4),U)),ou.add(UQ.c(2),ou.mul(UQ.c(6),U)));
  const b=ou.div(ou.sub(ou.mul(UQ.c(4),U),UQ.c(8)),ou.add(UQ.c(2),ou.mul(UQ.c(6),U)));
  function dual(R){return quotient(R,[R.z,R.z,R.o])}
  function linMatrix(R,kind,w0,d,a0,b0){
    const X=dual(R),x=X.v,o=ops(X),m=moments(X,x);
    const W=o.add(X.lift(w0),o.mul(x,X.lift(d))),v=kind==="half"?o.mul(X.c(1,2),o.add(X.o,o.mul(x,W))):o.mul(x,W);
    let h,rh,rz;
    if(kind==="half"){
      // p1/p0*x and 2p2/p0*x² vanish to first order at this center.
      h=[X.o];
      const A=o.div(o.mul(o.sub(X.c(2),v),W),o.mul(v,o.sub(v,X.o)));
      const B=o.div(o.mul(X.c(2),o.sub(v,X.o),o.sub(v,X.c(2))),o.pow(v,2));
      rh=[X.z,X.z,A,B];rz=m.shift(h);
    }else if(kind==="one"){
      h=[W,X.o];rh=m.basis(2);rz=[X.c(-1)];
    }else{
      const tz=o.div(o.pow(W,2),o.mul(o.sub(v,X.o),o.sub(v,X.c(2))));
      const qz=o.div(o.mul(X.c(-1),W,o.sub(o.mul(X.c(2),v),X.o)),o.pow(o.sub(v,X.o),2));
      const kv=o.div(o.add(o.mul(X.c(2),o.pow(v,2)),o.mul(X.c(-6),v),X.c(3)),o.mul(o.sub(v,X.o),o.sub(o.mul(X.c(2),v),X.o)));
      h=[tz,qz,X.o];rh=[X.z,X.z,o.mul(X.c(1,2),qz),X.o];rz=[X.c(-1),o.mul(x,kv)];
    }
    return {...m.matrix(X.lift(a0),X.lift(b0),h,rh,rz),X,h,rh,rz,m};
  }
  const hlin=linMatrix(UQ,"half",UQ.c(1,2),UQ.c(-3,4),a,b);
  check("half-linear first S",hlin.X.eq(hlin.S,hlin.X.z));
  check("half-linear cofactors",UQ.eq(hlin.X.get(hlin.q[0],1),UQ.neg(hlin.X.get(hlin.q[1],0)))&&UQ.eq(hlin.X.get(hlin.q[1],0),ou.mul(ou.pow(a,2),UQ.c(1,3360*360*24))));
  const olin=linMatrix(UQ,"one",UQ.c(-1,2),UQ.c(-1,6),a,b);
  check("one-linear first S",olin.X.eq(olin.S,olin.X.z));
  check("one-linear cofactors",UQ.eq(olin.X.get(olin.q[0],1),ou.mul(a,ou.sub(UQ.o,a),UQ.c(1,2880*360*24)))&&UQ.eq(olin.X.get(olin.q[1],0),ou.mul(ou.pow(a,2),UQ.c(1,2880*360*24))));
  for(const denom of [3,5]){
    const R=quotient(UQ,[UQ.c(1,denom),UQ.o,UQ.o]),w0=R.v,aa=R.lift(a),bb=R.lift(b),or=ops(R);
    let d;
    if(denom===3)d=R.c(-2,3);
    else{
      const u0=linMatrix(R,"zero",w0,R.z,aa,bb),u1=linMatrix(R,"zero",w0,R.o,aa,bb);
      const p0=u0.X.get(u0.S,1),p1=u1.X.get(u1.S,1);
      d=or.div(R.neg(p0),or.sub(p1,p0));
    }
    const q=linMatrix(R,"zero",w0,d,aa,bb);
    check("zero quadratic "+denom+" first S",q.X.eq(q.S,q.X.z),R.show(d));
    const r1=q.X.get(q.q[1],0),r0=q.X.get(q.q[0],1);
    const expected=denom===3?or.mul(r1,or.div(or.sub(R.o,aa),aa)):R.neg(r1);
    check("zero quadratic "+denom+" cofactor",R.eq(r0,expected)&&!R.eq(r1,R.z));
    if(denom===3){
      const hzero=q.m.read(q.m.basis(0),q.h,"I"),hfirst=q.m.read(q.m.basis(1),q.h,"I");
      check("zero A head-zero first-order",R.eq(q.X.get(hzero,0),R.z)&&R.eq(q.X.get(hzero,1),or.mul(R.c(2),q.X.get(hfirst,0))));
    }
  }
  return {status:"PASS",checks:checks.length,readout:checks,elapsed_ms:Date.now()-started};
}
if(typeof console!=="undefined") console.log(JSON.stringify(verifyReciprocalMoments(),null,2));
