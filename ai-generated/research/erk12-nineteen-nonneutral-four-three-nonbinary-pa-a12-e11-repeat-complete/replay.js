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



function cubic(F,f0,f1,f2) {
 const {add:A,mul:M,neg:N,z,o}=F,co=[f0,f1,f2];
 const add=(a,b)=>a.map((h,j)=>A(h,b[j])),neg=a=>a.map(N);
 const mul=(a,b)=>{
    const r=Array(5).fill(z);
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)r[i+j]=A(r[i+j],M(a[i],b[j]));
    for(let j=4;j>=3;j--)for(let k=0;k<3;k++)r[j-3+k]=A(r[j-3+k],N(M(r[j],co[k])));
    return r.slice(0,3);
 };
 const basis=[[o,z,z],[z,o,z],[z,z,o]], mat=a=>basis.map(e=>mul(a,e)).map((r,i,all)=>all.map(c=>c[i]));
 const det=ops(F).det;
 const norm=a=>F.norm(det(mat(a)));
 const inv=a=>{const m=mat(a),r=F.inv(det(m));return basis.map((_,j)=>M(r,det(m.map((row,i)=>row.map((v,k)=>k===j?basis[0][i]:v)))));};
 return {base:F,lift:a=>[a,z,z],z:[z,z,z],o:basis[0],t:basis[1],add,mul,neg,inv,norm};
}
function solve2(M,mat,rhs) {
 const d=M.det(mat);
 return [M.div(M.det([[rhs[0],mat[0][1]],[rhs[1],mat[1][1]]]),d),
    M.div(M.det([[mat[0][0],rhs[0]],[mat[1][0],rhs[1]]]),d)];
}
function audit(p) {
 const F=field(p),U=ops(F),z=F.z;
 const {C,mul,sub,div,pEv,pMul,pPow,pSub,pScale,pSum,cn,x}=U;
 const d5=[-1,20,-120,300,-330,132].map(C);
 const roots=Array.from({length:p},(_,i)=>pEv(d5,i)===0?i:null).filter(i=>i!==null);
 ck(roots.length===5,"fixed roots not split");
 function prim(f) {return [z,...f.map((v,i)=>div(v,C(i+1)))];}
 const deriv=f=>f.slice(1).map((v,i)=>mul(v,C(i+1)));
 const out=[];
 for(const a of roots)for(const e of roots)if(a!==e) {
   const t=div(a,C(2)), E=div(e,t), v=C(2);
   ck(E!==0&&E!==1&&E!==2,"fixed clock guard");
   const D6=[z,...d5.map((d,i)=>mul(d,U.pw(t,i+1)))],J=prim(D6);
   const jE=pEv(J,E),jA=pEv(J,v);
   const bet=roots.filter(h=>h!==a&&h!==e).map(h=>div(h,t));
   const P0=pMul(...bet.map(U.factor));
   const PN=pScale(P0,F.inv(pEv(P0,C(1))));
   const H=pMul(pPow(x,2),pSub(cn(2),x));
   const Qg=pMul(pPow(x,2),pPow(U.factor(E),2));
   const JF=f=>sub(mul(jE,pEv(prim(f),v)),mul(jA,pEv(prim(f),E)));
   const KE=U.interp([z,E,v],[0,1,0]);
   const guard=JF(pMul(PN,KE));
   const gg=[0,1,2].map(j=>pMul(Qg,pPow(x,j)));
   const evals=gg.map(g=>[pEv(deriv(g),v),JF(g)]);
   const mat=[[evals[0][0],evals[1][0]],[evals[0][1],evals[1][1]]];
   const det=U.det(mat);
   const [A,B]=solve2(U,mat,[F.o,F.z]);
   const [AA,BB]=solve2(U,mat,evals[2].map(F.neg));
   const g0=pSum(pScale(gg[0],A),pScale(gg[1],B)),
     g1=pSum(pScale(gg[0],AA),pScale(gg[1],BB),gg[2]);
   const pr0=deriv(g0),pr1=deriv(g1);
   const Lb=bet.map((b,j)=>U.interp(bet,bet.map((_,i)=>i===j?F.o:F.z)));
   const cs=bet.map(b=>[pEv(pr0,b),pEv(pr1,b)]),
         gs=bet.map(b=>[pEv(g0,b),pEv(g1,b)]);
   const ca=pSum(...bet.map((b,j)=>pScale(U.pNeg(pMul(gs[j],...cs.filter((_,k)=>k!==j))),Lb[j][2])));
   ck(ca.length===4&&ca[3]!==0,"line cubic");
   const K=cubic(F,div(ca[0],ca[3]),div(ca[1],ca[3]),div(ca[2],ca[3])),M=ops(K),r=K.t;
   const lift=f=>f.map(K.lift);
   const G=M.pSum(lift(g0),M.pScale(lift(g1),r)),PP=M.pSum(lift(pr0),M.pScale(lift(pr1),r));
   const ev=bet.map(K.lift), pp=ev.map(x=>M.pEv(PP,x));
   const gm=M.interp(ev,ev.map((x,j)=>M.N(M.div(M.pEv(G,x),pp[j]))));
   ck(gm.length<=2,"affine complement identity");
   const z2=M.sum(M.pEv(gm,M.C(2)),M.pEv(G,M.C(2)));
   const row=[sub(pEv(PN,E),pEv(H,E)),guard,det,ca[3],...pp.map(M.norm),M.norm(z2)];
   ck(row.every(x=>x!==0),"vanishing exact guard "+[p,a,e]);
   out.push(row);
 }
 ck(out.length===20,"orientation count");
 return [0,1,2,3,7].map(j=>out.reduce((r,v)=>F.mul(r,v[j]),1));
}
const expected={491:[119,450,338,212,131],1373:[520,870,178,712,770]};
for (const key of Object.keys(expected)) {
    const p=Number(key), checks=audit(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 cubic affine-ratio algebras:",checks.join(" "));
}
