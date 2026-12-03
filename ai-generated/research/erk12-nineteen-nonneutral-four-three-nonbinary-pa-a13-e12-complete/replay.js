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
 const deriv=(M,f)=>f.slice(1).map((v,i)=>M.sc(v,i+1));
 const out=[];
 const perms=([a,b,c])=>[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]];
 for(const a of roots)for(const e of roots)if(a!==e) {
   const t=div(a,C(2)), E=div(e,t), va=C(2);
   ck(E!==0&&E!==1&&E!==2,"fixed clock guard");
   const bs=roots.filter(h=>h!==a&&h!==e).map(h=>div(h,t));
   for(const bet of perms(bs)) { let mark=[];
   const b0=pMul(pPow(x,2),pPow(U.factor(E),2),U.factor(va));
   const sample=[0,1,2,3].map(C),cols=[0,1,2].map(j=>pMul(b0,pPow(x,j)));
   const matf=s=>bet.map(y=>cols.map(g=>sub(pEv(g,y),mul(s,sub(y,va),pEv(deriv(U,g),y)))));
   const ca=U.interp(sample,sample.map(s=>U.det(matf(s))));
   mark.push(ca[3]??0);
   ck(ca.length===4&&ca[3]!==0,"pencil cubic degree");
   const K=cubic(F,div(ca[0],ca[3]),div(ca[1],ca[3]),div(ca[2],ca[3])),M=ops(K),s=K.t;
   const colsK=cols.map(g=>g.map(K.lift)), betK=bet.map(K.lift),vak=K.lift(va);
   const mr=betK.map(y=>colsK.map(g=>M.sub(M.pEv(g,y),M.mul(s,M.sub(y,vak),M.pEv(deriv(M,g),y)))));
   const normr=colsK.map(g=>M.pEv(deriv(M,g),vak));
   const mat=[...mr.slice(0,2),normr],d0=M.det(mat);
   mark.push(M.norm(d0));
   const sol=[0,1,2].map(j=>M.div(M.det(mat.map((r,i)=>r.map((v,k)=>k===j?(i===2?M.o:M.z):v))),d0));
   const G=M.pSum(...colsK.map((g,j)=>M.pScale(g,sol[j])));
   const Gp=deriv(M,G),Gpp=deriv(M,Gp);
   ck(M.zero(M.sub(M.pEv(Gp,vak),M.o))&&mr.every(r=>M.zero(M.sum(...r.map((v,i)=>M.M(v,sol[i]))))),"pencil exact specialized root");
   const pn0=pMul(...bet.map(U.factor)),pn=pScale(pn0,F.inv(pEv(pn0,1))).map(K.lift);
   const Q5=M.pMul(pn,M.x,M.factor(vak)),Q5p=deriv(M,Q5);
   const c=M.N(M.div(Gpp[0],Q5p[0]));
   const ff=y=>M.sum(M.pEv(Gpp,y),M.mul(c,M.pEv(Q5p,y)));
   const gg=y=>M.mul(y,M.pEv(Q5p,y));
   const nodes=[...betK,vak];
   const mm=nodes.map(y=>{const f=ff(y),g=gg(y);return [M.mul(y,f),M.mul(y,g),f,g];});
   const right=nodes.map(y=>M.pEv(Gp,y));
   const de=M.det(mm);
   mark.push(M.norm(de));
   const nums=nodes.map((_,j)=>M.det(mm.map((r,i)=>r.map((v,k)=>k===j?right[i]:v))));
   const gate=M.sub(M.mul(nums[0],nums[3]),M.mul(nums[1],nums[2]));

   mark.push(M.norm(gate));
   const integrand=M.pMul(pn,M.x,M.factor(vak));
   const Lambda=[M.z,...integrand.map((r,j)=>M.rat(r,j+1))];
   const vaLam=M.pEv(Lambda,vak);
   const lm=betK.map(b=>M.sub(M.mul(vaLam,M.pEv(Gp,b)),M.pEv(Lambda,b)));
   mark.push(...lm.map(M.norm));
   ck(mark.every(x=>x!==0),"vanishing exact guard "+[p,a,e,bet]);
   out.push(mark);
   }
 }
 ck(out.length===120,"orientation count");
 return out[0].map((_,j)=>out.reduce((r,v)=>F.mul(r,v[j]),1));
}
const expected={491:[481,226,329,403,15,15,15],1373:[1330,211,916,145,294,294,294]};
for (const key of Object.keys(expected)) {
    const p=Number(key), checks=audit(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"120 fixed cubic pencils and both actual cuts:",checks.join(" "));
}
