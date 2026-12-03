
function ck(c,s){if(!c)throw Error(s);}
function qa(p) {
  const f=x=>((x%p)+p)%p, m=(a,b)=>f(a*b),d=(a,b)=>f(a-b),A=(a,b)=>f(a+b);
  function power(a,n){let h=1;while(n){if(n%2)h=m(h,a);a=m(a,a);n=Math.floor(n/2);}return h;}
  const inv=a=>{const b=power(a,p-2);ck(m(a,b)===1,"denominator");return b;};
  const div=(a,b)=>m(a,inv(b)), et=(r,x)=>r.reduceRight((s,a)=>f(m(s,x)+a),0);
  const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);
    a.forEach((v,i)=>b.forEach((w,j)=>{c[i+j]=A(c[i+j],m(v,w));}));
    return c;};
  const poly=(ls)=>ls.reduce((a,x)=>mul(a,[f(-x),1]),[1]);
  const ip=a=>[0,...a.map((v,i)=>div(v,i+1))];
  const F=[0,-1,20,-120,300,-330,132].map(f),J=ip(F);
  const roots=Array.from({length:p},(_,j)=>j).filter(j=>et([-1,20,-120,300,-330,132],j)===0);
  ck(roots.length===5,"split prime");
  const rows=[];
  for(const a of roots)for(const e of roots)if(a!==e){
    const u=d(1,a),y=d(1,e),[r,s,t]=roots.filter(j=>j!==a&&j!==e).map(j=>d(1,j));
    const [d0,d1,d2]=[f(-m(m(r,s),t)),A(A(m(r,s),m(r,t)),m(s,t)),f(-A(A(r,s),t))];
    const j0=d(div(power(y,3),3),div(m(u,power(y,2)),2));
    const j1=d(div(power(y,4),4),div(m(u,power(y,3)),3));
    const j2=d(div(power(y,5),5),div(m(u,power(y,4)),4));
    const G=d(m(j1,j1),m(j0,j2)),H=A(A(m(j1,d2),j2),m(j0,d1));
    const delta=A(m(j1,H),m(m(j0,j0),d0));
    const su=div(A(m(j2,H),m(m(j0,j1),d0)),delta),
          pr=div(d(m(m(j1,j1),d0),m(m(j2,j0),d0)),delta);
    ck(d(m(j1,su),m(j0,pr))===j2,"linear first");
    ck(A(m(m(j0,d0),su),m(H,pr))===m(j1,d0),"linear second");
    const discriminant=d(m(su,su),m(4,pr));
    const ev=x=>et([pr,f(-su),1],x);
    const bs=roots.filter(b=>b!==a&&b!==e),P=poly(bs);
    const IM=ip(mul(P,poly([0,a,1]))),Je=et(J,e),Ie=et(IM,e);
    const hval=e0=>d(m(Je,et(IM,e0)),m(Ie,et(J,e0)));
    const hs=bs.map(hval);
    const I2=ip(IM),Ie2=et(I2,e);
    const h2=b=>d(m(Je,et(I2,b)),m(Ie2,et(J,b)));
    const det=R=>f(m(R[0][0],d(m(R[1][1],R[2][2]),m(R[1][2],R[2][1])))
        -m(R[0][1],d(m(R[1][0],R[2][2]),m(R[1][2],R[2][0])))
        +m(R[0][2],d(m(R[1][0],R[2][1]),m(R[1][1],R[2][0]))));
    const cv=X=>det(bs.map((b,i)=>[m(d(b,e),et(J,b)),m(d(X,d(1,b)),hs[i]),h2(b)]));
    const f0=cv(0),f1=d(cv(1),f0),norm=A(A(m(f0,f0),m(m(f0,f1),su)),m(m(f1,f1),pr));

    const q0=[0,0],q1=[1,0],X=[0,1],Z=[su,f(-1)];
    const qA=([a,b],[c,d])=>[A(a,c),A(b,d)];
    const qS=(a,c)=>a.map(v=>m(v,c));
    const qM=([a,b],[c,d])=>[f(m(a,c)-m(pr,m(b,d))),f(m(a,d)+m(b,c)+m(su,m(b,d)))];
    const qP=(a,n)=>Array(n).fill(a).reduce(qM,q1);
    const qEval=(a,X)=>a.reduceRight((w,v)=>qA(qM(w,X),[v,0]),q0);
    const fP=poly([r,s,t]); // monic reflected complementary cubic
    const gg=qA(qM(qEval(fP,X),qP(Z,3)),
                 qS(qM(qM(qEval(fP,Z),qP(X,2)),qA(qS(Z,3),qS(X,-2))),-1));
    const gnorm=A(A(m(gg[0],gg[0]),m(m(gg[0],gg[1]),su)),m(m(gg[1],gg[1]),pr));
    const qnorm=([a,b])=>A(A(m(a,a),m(m(a,b),su)),m(m(b,b),pr));
    const qI=([a,b])=>qS([A(a,m(su,b)),f(-b)],inv(qnorm([a,b])));
    const qD=(a,b)=>qM(a,qI(b)),qsub=(a,b)=>qA(a,qS(b,-1)),C=n=>[f(n),0],
          qsum=(...a)=>a.reduce(qA,q0),qmul=(...a)=>a.reduce(qM,q1),
          qRat=(a,n)=>qS(a,inv(f(n)));
    const pv=qEval(fP,X),pz=qEval(fP,Z),pa=qEval(fP,C(u));
    const Vmu=qsub(C(j1),qS(Z,j0)), Zmu=qsub(C(j1),qS(X,j0));
    const Mv=qD(Vmu,qM(qsub(X,C(u)),qsub(X,Z))),
          Mz=qD(Zmu,qM(qsub(Z,C(u)),qsub(Z,X)));
    const Ma=qsub(qsub(C(div(m(y,y),2)),Mv),Mz),
          Sa=qD(Ma,C(u)), Qa=qS(qA(qD(qM(pv,Mv),X),qD(qM(pz,Mz),Z)),-1);
    const mat=bs.map((b,i)=>[m(d(b,e),et(J,b)),hs[i],m(b,hs[i])]);
    const Mdet=det(mat), r2=bs.map(h2);
    const detAt=j=>det(mat.map((r,i)=>r.map((v,k)=>k===j?r2[i]:v)));
    const kp0=div(detAt(1),Mdet),kp1=div(detAt(2),Mdet);
    const pB=qA(C(kp0),qS(qsub(q1,X),kp1));
    const mark=[Mdet];
    for(const latest of [1,2]) {
       let alpha,gamma,qs,ellz;
       if(latest===1){ // fourth a at 16, clean D=17
          alpha=qS(qD(qP(Z,2),pz),div(-1,2));
          gamma=qRat(qS(qM(alpha,Z),2),3);
          qs=qM(pz,qD(qS(qsub(qS(Z,3),C(2*u)),m(u,u)),qP(Z,3)));
          ellz=q0;
       }else{          // D=16, fourth a at 17
          qs=qD(qS(pz,power(u,3)),qM(qP(Z,2),qsub(C(3*u),qS(Z,2))));
          alpha=qS(qI(qs),div(-m(u,u),2));
          gamma=qS(alpha,div(2*u,3));
          ellz=qD(qM(qs,qA(qRat(qP(Z,2),2),qM(alpha,pz))),qS(pz,u));
       }
       const V0=qA(qRat(qP(X,2),2),qM(alpha,pv)),
             V1=qA(qRat(qP(X,3),3),qM(gamma,pv));
       const sd=qD(qsub(V1,qS(V0,u)),qsub(Z,C(u))), sa=qsub(V0,sd);
       const ellv=qD(qA(qD(qM(qs,sa),C(u)),qD(qM(pz,sd),Z)),pv);
       const ellu=qA(ellz,qD(qM(qsub(C(u),Z),qsub(ellv,ellz)),qsub(X,Z)));
       const XB=qM(pB,Mv);
       const a0=qA(qS(Sa,div(m(u,u),2)),qM(alpha,Qa)),
             a1=qA(qS(Sa,div(power(u,3),3)),qM(gamma,Qa));
       const XD=qD(qsub(qsub(a1,qS(a0,u)),qM(qsub(X,C(u)),XB)),qsub(Z,C(u)));
       const XS=qsub(qsub(a0,XB),XD);
       const gate=qsub(qsum(qD(qM(pv,XB),X),qD(qM(pz,XD),Z),qD(qM(qs,XS),C(u))),qM(Qa,ellu));
       mark.push(qnorm(qs),qnorm(pv),qnorm(pz),qnorm(pB),qnorm(Mv),qnorm(gate));
    }
    const row=[G,delta,pr,discriminant,ev(u),Je,...hs,norm,gnorm,...mark];
    ck(row.every(v=>v!==0),"gate dropped "+[p,a,e,row]);
    rows.push(row);
  }
  ck(rows.length===20,"orientation");
  return rows[0].map((_,j)=>rows.reduce((a,row)=>m(a,row[j]),1));
}
const expected={
 787:[465,433,179,167,528,260,153,539,181,168,595,249,409,545,545,603,531,573,617,545,545,603,531,120],
 1373:[825,1183,129,482,611,1026,928,324,1084,532,947,239,545,24,24,1042,718,640,1291,24,24,1042,718,1286],
};
for(const p of [787,1373]) {
    const checks=qa(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");

    console.log(p,"20 fixed orientations, both honest-clock embeddings:",checks.join(" "));
}
