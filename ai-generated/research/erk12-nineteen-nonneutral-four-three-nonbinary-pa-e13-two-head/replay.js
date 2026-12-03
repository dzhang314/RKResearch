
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
    const row=[G,delta,pr,discriminant,ev(u),Je,...hs,norm,gnorm];
    ck(row.every(x=>x!==0),"exact gate dropped "+[p,a,e,row]);
    rows.push(row);
  }
  ck(rows.length===20,"orientation");
  return rows[0].map((_,j)=>rows.reduce((a,row)=>m(a,row[j]),1));
}
const expected={
 787:[465,433,179,167,528,260,153,539,181,168,595],
 1373:[825,1183,129,482,611,1026,928,324,1084,532,947],
};
for(const p of [787,1373]) {
    const checks=qa(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 fixed orientations, both honest-clock embeddings:",checks.join(" "));
}
