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




function audit(p){
 const F=field(p),M=ops(F),{C,sub,mul,pSub,pMul,pPow,pScale,pSum,pEv,pc,x,factor,pNeg}=M;
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv([-1,20,-120,300,-330,132].map(C),i)===0);
 ck(roots.length===5,"five fixed simple split roots");
 const J=[M.z,...[0,-1,20,-120,300,-330,132].map((v,j)=>M.rat(C(v),j+1))];
 const Ipoly=a=>[M.z,...a.map((v,j)=>M.rat(v,j+1))];
 const dp=a=>a.slice(1).map((c,j)=>M.sc(c,j+1));
 const out=[];
 for(const a of roots)for(const e of roots)if(a!==e){
    const bs=roots.filter(b=>b!==a&&b!==e),sites=[...bs,a];
    const P=pMul(...bs.map(factor)),model=pMul(P,x,factor(e),factor(1)),IM=Ipoly(model);
    const H=pSub(pScale(IM,pEv(J,e)),pScale(J,pEv(IM,e))),q=sites.map(x=>pEv(H,x));

    ck(q.every(v=>v!==0)&&pEv(J,e)!==0,"fixed H1 and J guard");
    const basic=[pMul(pPow(x,2),factor(e)),pMul(pPow(x,2),pPow(factor(e),2))];
    function derivativeC(base,scale){
      const basis=[0,1,2,3].map(j=>pMul(base,pPow(x,j))),mt=sites.map(y=>basis.map(g=>pEv(dp(g),y))),de=M.det(mt);
      if(de===0)throw Error("zero derivative rank "+[p,a,e,scale]);
      return sites.map((_,i)=>{
         const rhs=q.map((z,j)=>j!==i?0:scale===1?z:mul(z,sites[i]));
         const u=sites.map((_,j)=>M.div(M.det(mt.map((r,b)=>r.map((v,k)=>k===j?rhs[b]:v))),de));
         return sites.map(y=>M.sum(...basis.map((g,j)=>mul(pEv(g,y),u[j]))));
      });
    }
    const models=[derivativeC(basic[0],1),derivativeC(basic[1],2),derivativeC(basic[1],1)];
    const w=sites.map((y,i)=>M.I(M.mul(...sites.filter((_,j)=>i!==j).map(v=>sub(y,v)))));
    const ce=[w,w.map((v,i)=>mul(v,sites[i]))];
    const zero=()=>new Map(),key=(a,b)=>a*64+b, recover=k=>[Math.floor(k/64),k%64],
          mono=(a,b,c)=>c===0?zero():new Map([[key(a,b),c]]),
          add=(a,b)=>{const r=new Map(a);for(const [k,y] of b){
             const z=F.add(r.get(k)??0,y);if(z)r.set(k,z);else r.delete(k);
          }return r;},
          sc=(a,k)=>k===0?zero():new Map([...a].map(([b,v])=>[b,mul(k,v)]));
    const bi=(a,b)=>{let r=zero();for(const [id,x] of a)for(const [jd,y] of b){
      const k=id+jd,z=F.add(r.get(k)??0,mul(x,y));if(z)r.set(k,z);else r.delete(k);
    }return r;};
    const bsum=(...ls)=>ls.reduce(add,zero()), bmul=(...ls)=>ls.reduce(bi,mono(0,0,1));
    const R=sites.map(y=>bsum(mono(0,0,1),mono(1,0,y),mono(0,1,mul(y,y))));
    const f0=sites.map((_,i)=>bmul(...R.filter((_,j)=>i!==j)));
    const evals=models.map(tab=>sites.map((y,i)=>bmul(R[i],bsum(...sites.map((_,j)=>sc(f0[j],M.div(tab[j][i],q[i])))))));
    const H3=[sub(sites[1],sites[2]),sub(sites[2],sites[0]),sub(sites[0],sites[1]),0];
    const line=sites.slice(0,3).map((_,k)=>M.sum(...sites.slice(0,3).map((v,i)=>M.div(M.mul(H3[i],models[0][3][i],M.pw(v,k)),q[i]))));
    const rowA=[1,a,mul(a,a)];
    const pt=[0,1,2].map(j=>sub(mul(rowA[(j+1)%3],line[(j+2)%3]),mul(rowA[(j+2)%3],line[(j+1)%3])));
    const read=x=>M.sum(pt[0],mul(pt[1],x),M.mul(pt[2],x,x));
    ck(read(a)===0&&sites.slice(0,3).every(x=>read(x)!==0),"single forbidden point");
    const pols=[bsum(...evals[0].map((f,i)=>sc(f,H3[i]))),
                bsum(...evals[1].map((f,i)=>sc(f,w[i]))),
                bsum(...evals[2].map((f,i)=>sc(f,w[i])))];
    const card=sites.slice(0,3).map((y,i)=>M.interp(sites.slice(0,3),sites.slice(0,3).map((_,j)=>i===j?1:0)));
    const [fcoeff,acoeff]=[evals[2],evals[1]].map(rs=>[0,1,2].map(k=>bsum(...card.map((P,i)=>sc(rs[i],P[k]??0)))));
    const psub=(p,q)=>add(p,sc(q,-1));
    const ind=(i,j)=>psub(bi(fcoeff[i],acoeff[j]),bi(fcoeff[j],acoeff[i]));
    const aa=ind(2,0),bb=ind(2,1),cc=ind(1,0);
    const resG=psub(bi(aa,aa),bi(bb,cc));
    const monos=d=>Array.from({length:d+1},(_,j)=>Array.from({length:d-j+1},(_,k)=>key(j,k))).flat();
    function rank(columns,all) {
       const n=all.length, piv=Array(n).fill(null);
       const idx=Array(4096).fill(-1);all.forEach((a,i)=>{idx[a]=i;});
       let rank=0;
       for(const f0 of columns){
         const r=new Uint32Array(n);
         for(const [k,v] of f0)r[idx[k]]=v;
         for(let j=0;j<n;j++){
            const t=r[j]; if(t===0)continue;
            const lead=piv[j];
            if(lead===null){
               const iv=F.inv(t);
               for(let k=j;k<n;k++)r[k]=(r[k]*iv)%p;
               piv[j]=r;rank++;break;
            }
            for(let k=j;k<n;k++){
               const h=(r[k]-t*lead[k])%p;
               r[k]=h<0?h+p:h;
            }
         }
         if(rank===n-7)break;
       }
       return rank;
    }
    const degree=19,ms=monos(degree);
    const cols=pols.flatMap(f=>monos(degree-4).map(k=>bi(f,new Map([[k,1]]))));
    cols.push(...monos(degree-16).map(k=>bi(resG,new Map([[k,1]]))));
    const rnk=rank(cols,ms);
    ck(rnk===203,"rank defect "+[p,a,e,rnk]);
    out.push(rnk);
 }
 ck(out.length===20,"orientation count");
 console.log(p,"20 orientations; seven-boundary degree-19 rank",Math.min(...out),"of 210");
}
for(const p of [653,1373]) audit(p);
