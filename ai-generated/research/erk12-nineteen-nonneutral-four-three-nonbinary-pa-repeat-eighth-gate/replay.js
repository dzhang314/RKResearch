"use strict";

function ck(ok,why) { if (!ok) throw new Error(why); }
function field(p) {
    const f=x=>((x%p)+p)%p;
    const add=(a,b)=>f(a+b), mul=(a,b)=>f(a*b), neg=a=>f(-a);
    function pow(a,k){let r=1;while(k){if(k%2)r=mul(r,a);a=mul(a,a);k=Math.floor(k/2);}return r;}
    const inv=a=>{const b=pow(a,p-2);ck(mul(a,b)===1,"zero base denominator");return b;};
    return {lift:f,z:0,o:1,add,mul,neg,inv,norm:x=>x,base:null};
}
function quad(E,f0,f1) {
    const {add:A,mul:M,neg:N,z,o}=E;
    const add=([a,b],[c,d])=>[A(a,c),A(b,d)];
    const neg=([a,b])=>[N(a),N(b)];
    const mul=([a,b],[c,d])=>{
        const k=M(b,d);
        return [A(M(a,c),N(M(f0,k))),A(A(M(a,d),M(b,c)),N(M(f1,k)))];
    };
    function norm0([a,b]){return A(M(a,A(a,N(M(f1,b)))),M(f0,M(b,b)));}
    function inv(x) {
        const [a,b]=x, r=E.inv(norm0(x));
        return [M(A(a,N(M(f1,b))),r),M(N(b),r)];
    }
    return {lift:a=>[a,z],z:[z,z],o:[o,z],t:[z,o],add,mul,neg,inv,norm:x=>E.norm(norm0(x)),base:E};
}
function ops(F) {
    const {add:A,mul:M,neg:N,inv:I,z,o}=F;
    const C=n=>F.base?F.lift(ops(F.base).C(n)):F.lift(n);
    const sum=(...a)=>a.reduce(A,z), mul=(...a)=>a.reduce(M,o);
    const sub=(a,b)=>A(a,N(b)), sc=(a,n)=>M(a,C(n)), rat=(a,n)=>M(a,I(C(n)));
    const div=(a,b)=>M(a,I(b)), pw=(a,n)=>mul(...Array(n).fill(a));
    const zero=a=>F.base? a.every(x=>ops(F.base).zero(x)):a===0;
    const norm=F.norm;
    const tr=a=>{const b=a.slice();while(b.length&&zero(b[b.length-1]))b.pop();return b;};
    function pSum(...arr) {
        return arr.reduce((a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>A(a[i]??z,b[i]??z))),[]);
    }
    const pScale=(a,k)=>tr(a.map(v=>M(v,k))), pNeg=a=>pScale(a,N(o));
    const pSub=(a,b)=>pSum(a,pNeg(b));
    function times(a,b){
        if(!a.length||!b.length)return [];
        const r=Array(a.length+b.length-1).fill(z);
        a.forEach((x,i)=>b.forEach((y,j)=>{r[i+j]=A(r[i+j],M(x,y));}));return tr(r);
    }
    const pMul=(...a)=>a.reduce(times,[o]);
    const pPow=(a,n)=>pMul(...Array(n).fill(a));
    const pRat=(a,n)=>pScale(a,I(C(n))), pSc=(a,n)=>pScale(a,C(n));
    const pEv=(a,s)=>a.reduceRight((u,v)=>A(M(u,s),v),z);
    const pc=a=>tr([a]), x=[z,o], cn=n=>pc(C(n));
    const factor=a=>[N(a),o];
    function pDivExact(a,b) {
        let rem=a.slice(), q=Array(Math.max(0,a.length-b.length+1)).fill(z);
        ck(!zero(b[b.length-1]),"zero polynomial leader");
        const lead=I(b[b.length-1]);
        while(rem.length>=b.length) {
            const j=rem.length-b.length, c=M(rem[rem.length-1],lead);
            q[j]=c;
            rem=pSub(rem,[...Array(j).fill(z),...pScale(b,c)]);
        }
        ck(!rem.length,"nonzero exact quotient remainder");
        return tr(q);
    }
    function det(rows){
        if(!rows.length)return o;
        return sum(...rows[0].map((b,j)=>{
            const v=M(b,det(rows.slice(1).map(row=>row.filter((_,k)=>k!==j))));
            return j%2 ? N(v):v;
        }));
    }
    function resultant(f,g,m,n){
        ck(f.length===m+1&&g.length===n+1,"degree drop");
        return det(Array.from({length:m+n},(_,j)=>Array.from({length:m+n},(_,k)=>{
            const i=j<n ? m + j - k : n + j - n - k;
            const q=j<n?f:g;
            return q[i]??z;
        })));
    }
    function interp(nodes,values){
        const pols=nodes.map((u,i)=>{
            const oth=nodes.filter((_,j)=>j!==i);
            return pScale(pMul(...oth.map(factor)),div(values[i],mul(...oth.map(v=>sub(u,v)))));
        });
        return pSum(...pols);
    }
    return {C,sum,mul,sub,sc,rat,div,pw,zero,norm,z,o,A,M,N,I,
        tr,pSum,pScale,pNeg,pSub,pMul,pPow,pRat,pSc,pEv,pc,x,cn,factor,pDivExact,det,resultant,interp};
}


function audit(p) {
 const F=field(p), R=ops(F);
 const {C,sum,mul,sub,div,pEv,pMul,pPow,pc,pSub,pScale,factor,pSum,x,cn}=R;
 const d5=[-1,20,-120,300,-330,132].map(C);
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv(d5,i)===0);
 ck(roots.length===5,"fixed roots not split");
 const rows=[];
 for(const a of roots) for(const e of roots) if(a!==e) {
   const t=div(a,C(2)), E=div(e,t);
   const P=pMul(...roots.filter(z=>z!==a&&z!==e).map(z=>[F.neg(z),t]));
   const pn=pScale(P,F.inv(pEv(P,C(1)))), p0=pn[0];
   const int=(f)=>sum(...f.map((c,j)=>div(mul(c,R.pw(E,j+1)),C(j+1))));
   const lin=f=>[int(pMul(x,f)),F.neg(int(f))];
   const G=pMul(pPow(x,2),pPow(pSub(x,cn(2)),2));
   const M2=int(pMul(pSub(pc(E),x),G));
   const A=int(pMul(pSub(x,cn(2)),pn));
   const L=int(pMul(x,pSub(x,cn(2)),pn));
   const F2=pMul(factor(C(1)),factor(C(2)));
   const If=lin(F2), D=lin(pMul(x,F2)), N=lin(pMul(pPow(x,2),F2));
   const QQ=pSum(If,[div(L,p0),F.neg(div(A,p0))]);
   const origin=pSub(pMul(D,D),pMul(N,QQ));
   ck(origin.length===3,"origin leader");
   const H=quad(F,div(origin[0],origin[2]),div(origin[1],origin[2]));
   const S=H.t,U=ops(H);
   const DS=U.pEv(D.map(H.lift),S),NS=U.pEv(N.map(H.lift),S);
   const Z=U.div(NS,DS),PNZ=U.pEv(pn.map(H.lift),Z);
   const B=U.pMul(U.x,U.factor(U.o),U.factor(U.C(2)),U.factor(S));
   const BZ=U.pEv(B,Z);
   const JB=U.sum(...B.map((r,j)=>U.rat(U.mul(r,U.pw(Z,j+1)),j+1)));
   const W0=U.pEv([0,0,0,-20,15,-3].map(U.C),Z);
   const W1=U.pEv([14,-3,-3].map(U.C),Z);
   const W=U.sum(U.rat(W0,12),U.rat(U.mul(W1,PNZ),12),
      U.div(U.rat(U.sc(U.mul(H.lift(M2),BZ),5),4),DS));
   const Wscale=U.sub(U.sub(U.sum(U.pw(Z,2),Z),U.rat(U.C(19),3)),
      U.rat(U.sc(U.mul(U.sum(S,U.C(3)),U.sub(Z,U.C(2))),5),4));
   const gate=U.sub(U.sc(JB,5),U.sub(W,U.mul(Wscale,PNZ)));
   rows.push([origin[2],U.norm(DS),U.norm(gate)]);
   ck([origin[2],U.norm(DS),U.norm(gate)].every(r=>r!==0),"zero quadratic guard "+[p,a,e]);
 }
 ck(rows.length===20,"orientation count");
 return rows[0].map((_,i)=>rows.reduce((r,v)=>F.mul(r,v[i]),1));
}
const expected={787:[95,173,632],1373:[483,752,162]};
for(const key of Object.keys(expected)) {
    const p=Number(key), out=audit(p);
    ck(out.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 oriented quadratic algebras:",out.join(" "));
}
