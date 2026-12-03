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



function pad(M,f,g,m,n) {
   const rows=Array.from({length:m+n},(_,i)=>Array.from({length:m+n},(_,j)=>{
      const k=i<n ? m+i-j : n+i-n-j;
      return (i<n?f:g)[k]??M.z;
   }));
   const count=a=>{let s=0;while(a){a&=a-1;s++;}return s;};
   const N=m+n,D=Array(1<<N).fill(M.z);
   D[0]=M.o;
   for(let i=0;i<(1<<N)-1;i++){
      const row=count(i),v=D[i];
      if(M.zero(v))continue;
      for(let c=0;c<N;c++)if(!(i&(1<<c))) {
         const y=rows[row][c]; if(M.zero(y))continue;
         const x=M.M(v,y),j=i|(1<<c);
         D[j]=M.A(D[j],count(i>>(c+1))%2?M.N(x):x);
      }
   }return D[(1<<N)-1];
}
function audit(p) {
 const F=field(p),U=ops(F),zz=F.z;
 const {C,mul,sub,sum,div,pEv,pMul,pPow,pc,pSub,pScale,pSum,cn,x}=U;
 const d5=[-1,20,-120,300,-330,132].map(C);
 const roots=Array.from({length:p},(_,i)=>pEv(d5,i)===0?i:null).filter(i=>i!==null);
 ck(roots.length===5,"fixed roots not split");
 function prim(f) {return [zz,...f.map((v,i)=>div(v,C(i+1)))];}
 function qr(f,g) {let r=f;while(r.length>=g.length&&r.length){
   const t=r.length-g.length,k=div(r[r.length-1],g[g.length-1]);r=pSub(r,[...Array(t).fill(0),...pScale(g,k)]);
 }return r;}
 function gcd(f,g){for(let a=f,b=g;;){if(!b.length)return pScale(a,F.inv(a[a.length-1]));[a,b]=[b,qr(a,b)];}}
 const out=[];
 const perms=([a,b,c])=>[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]];
 for(const a of roots)for(const e of roots)if(a!==e) {
   const t=div(a,C(2)), E=div(e,t), a0=C(2);
   ck(E!==0&&E!==1&&E!==2,"fixed clock guard");
   const D6=[zz,...d5.map((d,i)=>mul(d,U.pw(t,i+1)))],J=prim(D6);
   const jE=pEv(J,E),jA=pEv(J,a0);
   const bs=roots.filter(h=>h!==a&&h!==e).map(h=>div(h,t));
   for(const bet of perms(bs)){
   const P0=pMul(...bet.map(U.factor));
   const PN=pScale(P0,F.inv(pEv(P0,C(1))));
   const K_E=U.interp([zz,E,a0],[0,1,0]);
   const JF=f=>sub(mul(jE,pEv(prim(f),a0)),mul(jA,pEv(prim(f),E)));
   const K=div(mul(sub(a0,E),JF(pMul(PN,K_E))),pEv(PN,E));
   const lam=pEv(prim(pMul(x,U.factor(a0),PN)),E);
   const nodes=[...bet,a0],basis=[1,2,3,4,5].map(j=>pPow(x,j));
   const integ=poly=>pEv(prim(poly),E);
   const second=poly=>sub(JF(prim(poly)),mul(K,pEv(poly,E)));
   const selected=[bet[0],bet[1],a0];
   const mat=[basis.map(integ),basis.map(second),...selected.map(y=>basis.map(q=>pEv(q,y)))];
   const det=U.det(mat);
   const js=bet.map((_,i)=>[0,0,...bet.map((_,j)=>i===j?1:0)]);
   const ways=js.map(rhs=>[0,...basis.map((_,j)=>div(U.det(mat.map((r,i)=>r.map((v,k)=>j===k?rhs[i]:v))),det))]);

   const eta=ways.map(q=>pEv(q,bet[2]));
   ck(eta[2]===0,"terminal alias dependence");
   const k2=F.neg(div(mul(eta[0],sub(bet[2],bet[0])),mul(eta[1],sub(bet[2],bet[1]))));
   const s=[pc(F.o),pc(k2),pc(sum(eta[0],mul(eta[1],k2))),x];
   const lamb=nodes.map((v,j)=>U.interp(nodes,nodes.map((_,i)=>i===j?1:0))[3]);
   const gates=[0,1].map(power=>pSum(...nodes.map((v,i)=>{
      const ml=pSum(...ways.map((m,j)=>pScale(s[[0,1,3][j]],mul(pEv(prim(m),v),U.pw(selected[j],power)))));
      return pScale(pMul(ml,...s.filter((_,k)=>k!==i)),lamb[i]);
   })));
   const r0=pad(U,gates[0],gates[1],2,2);
   const row=[K,lam,det,...eta.slice(0,2),k2,pEv(s[2],zz),gates[0][2],gates[1][2],r0];
   ck(row.every(x=>x!==0&&x!==undefined),"vanishing exact guard "+[p,a,e,bet]);
   out.push(row);
   }
 }
 ck(out.length===120,"orientation and root-order count");
 return out[0].map((_,j)=>out.reduce((r,v)=>F.mul(r,v[j]),1));
}
const expected={491:[164,293,405,1,1,1,1,334,249,227],1373:[1022,406,456,1,1,1,1,70,945,788]};
for (const key of Object.keys(expected)) {
    const p=Number(key), checks=audit(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"120 fixed ordered quadratic comparisons:",checks.join(" "));
}
