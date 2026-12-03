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
    function detFast(rows) {
        const n=rows.length, d=Array(1<<n).fill(z),pc=Array(1<<n).fill(0);
        d[0]=o;
        for(let mask=1;mask<(1<<n);mask++)pc[mask]=pc[mask>>1]+(mask&1);
        for(let mask=0;mask<(1<<n)-1;mask++) {
            for(let j=0;j<n;j++) if(!(mask&(1<<j))) {
                const v=M(rows[pc[mask]][j],d[mask]), dest=mask|(1<<j);
                d[dest]=A(d[dest],pc[mask>>(j+1)]%2?N(v):v);
            }
        }
        return d.at(-1);
    }
    function resultant(f,g,m,n){
        ck(f.length===m+1&&g.length===n+1,"degree drop");
        return detFast(Array.from({length:m+n},(_,j)=>Array.from({length:m+n},(_,k)=>{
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




function polyAlg(F,co) {
 const z=F.z,o=F.o,A=F.add,M=F.mul,N=F.neg, n=co.length, O=ops(F);
 const add=(a,b)=>a.map((x,i)=>A(x,b[i])), neg=a=>a.map(N);
 const mul=(a,b)=>{
    const r=Array(2*n-1).fill(z);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)r[i+j]=A(r[i+j],M(a[i],b[j]));
    for(let j=r.length-1;j>=n;j--)for(let k=0;k<n;k++)r[j-n+k]=A(r[j-n+k],N(M(r[j],co[k])));
    return r.slice(0,n);
 };
 const basis=Array.from({length:n},(_,j)=>Array.from({length:n},(_,i)=>i===j?o:z));
 const mat=a=>basis.map(e=>mul(a,e)).map((r,i,all)=>all.map(c=>c[i]));
 const norm=a=>O.det(mat(a));
 const inv=a=>{const m=mat(a),r=F.inv(O.det(m));return basis.map((_,j)=>M(r,O.det(m.map((row,i)=>row.map((v,k)=>k===j?basis[0][i]:v)))));};
 return {base:F,lift:a=>[a,...Array(n-1).fill(z)],z:Array(n).fill(z),o:basis[0],t:basis[1],add,mul,neg,inv,norm};
}
function audit(p){
 const F=field(p),M=ops(F),{C,sub,mul,pSub,pMul,pPow,pScale,pSum,pEv,pc,x,factor,pNeg}=M;
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv([-1,20,-120,300,-330,132].map(C),i)===0);
 ck(roots.length===5,"five fixed simple split roots");
 const dp=a=>a.slice(1).map((c,j)=>M.sc(c,j+1));
 const out=[];
 for(const a of roots)for(const e of roots)if(a!==e){
    const bs=roots.filter(b=>b!==a&&b!==e),sites=[...bs,a];


    const baseT=pMul(pPow(x,2),factor(e)),basis=[0,1,2,3].map(j=>pMul(baseT,pPow(x,j)));
    const mat=sites.map(y=>basis.map(g=>pEv(dp(g),y))),det0=M.det(mat);
    ck(det0!==0,"T derivative determinant");
    const TT=sites.map((_,j)=> {
       const sol=sites.map((_,l)=>M.div(M.det(mat.map((r,i)=>r.map((v,k)=>k===l?(i===j?1:0):v))),det0));
       return pSum(...basis.map((g,l)=>pScale(g,sol[l])));
    });
    const TV=TT.map(g=>sites.map(y=>pEv(g,y)));
    const w=sites.map((y,i)=>M.I(M.mul(...sites.filter((_,j)=>i!==j).map(v=>sub(y,v)))));

    const TMat=sites.map((y,i)=>sites.map((x,j)=>M.div(TV[j][i],sub(x,e))));
    const evals=[0,1,2,3,4].map(C);
    const chi=M.interp(evals,evals.map(z=>M.det(TMat.map((r,i)=>r.map((v,j)=>sub(i===j?z:0,v))))));
    ck(chi.length===5&&chi[4]===1&&chi[0]!==0,"characteristic deg/unit");
    const K=polyAlg(F,chi.slice(0,4)),O=ops(K), b=K.t;
    const L=TMat.map((r,i)=>r.map((_,j)=>O.sub(K.lift(TMat[j][i]),i===j?b:K.z)));
    const inds=[0,1,2,3];
    let pv=null;
    search:for(const j of inds)for(const i of inds){
       const plan=L.filter((_,k)=>k!==i), A=plan.map(r=>r.filter((_,k)=>k!==j));
       const d=O.det(A);
       if(O.norm(d)===0)continue;
       const ids=inds.filter(k=>k!==j),sol=ids.map((_,k)=>O.div(O.det(A.map((r,m)=>r.map((v,l)=>l===k?K.neg(plan[m][j]):v))),d));
       const can=inds.map(k=>k===j?K.o:sol[ids.indexOf(k)]);
       ck(L.every(r=>O.zero(O.sum(...r.map((v,i)=>K.mul(v,can[i]))))),"null row");
       if(can.some(x=>O.norm(x)===0))continue;
       pv=can; break search;
    }
    ck(pv!==null,"no projective eigenline pivot "+[p,a,e]);
    const HF=pMul(pPow(x,2),pPow(factor(e),2)), BF=[0,1,2,3].map(j=>pMul(HF,pPow(x,j)));
    const DF=sites.map(y=>BF.map(g=>pEv(dp(g),y))), dF=M.det(DF);
    ck(dF!==0,"F derivative determinant");
    const FF=sites.map((_,j)=>{
       const cof=sites.map((_,k)=>M.div(M.det(DF.map((r,i)=>r.map((v,l)=>l===k?(i===j?1:0):v))),dF));
       return pSum(...BF.map((g,k)=>pScale(g,cof[k])));
    });
    const FFv=FF.map(g=>sites.map(y=>pEv(g,y)));
    const sk=w.map((v,i)=>O.div(K.lift(v),pv[i])), ysk=sites.map(K.lift), ek=K.lift(e);
    function ratio(bank,n){
       const vals=ysk.map((_,i)=>O.div(O.sum(...sk.map((s,j)=>O.mul(s,K.lift(bank[j][i]),O.pw(ysk[j],n)))),sk[i]));
       return O.interp(ysk,vals);
    }
    const FT=[0,1,2].map(n=>ratio(FFv,n));
    const f1=O.pSub(FT[1],O.pScale(FT[0],ek)),f2=O.pSub(FT[2],O.pScale(FT[1],ek));
    const syn=r=>[0,1,2].map(j=>O.sum(...Array.from({length:3-j},(_,k)=>O.M(O.pw(ek,k),r[j+1+k]??K.z))));
    const s1=syn(f1),s2=syn(f2);
    const co=(r,i)=>r[i]??K.z;
    const cr=(i,j)=>O.sub(K.mul(co(s1,i),co(s2,j)),K.mul(co(s1,j),co(s2,i)));
    const R=O.sub(O.pw(cr(2,0),2),O.M(cr(2,1),cr(1,0)));
    const mark=O.norm(R);
    ck(mark!==0,"quadratic C gate norm "+[p,a,e]);
    out.push(mark);
 }
 ck(out.length===20,"orientation count");
 return out.reduce((z,r)=>F.mul(z,r),1);
}
const expected={491:70,787:773,1373:294};
for(const p of [491,787,1373]) {
  const v=audit(p);
  ck(v===expected[p],"checksum");
  console.log(p,"20 fixed orientations, C-gate quartic norm product",v);
}
