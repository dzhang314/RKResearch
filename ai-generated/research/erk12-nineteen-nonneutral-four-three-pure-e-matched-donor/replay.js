"use strict";
// Exact split-root primitive at the actual earlier fixed clock.
function check(ok){if(!ok)throw new Error("fixed primitive");}
const expected={653:344,787:341};
for(const key of Object.keys(expected)){
    const p=Number(key), mod=x=>((x%p)+p)%p;
    function power(x,n){let v=1;for(let j=0;j<n;j++)v=mod(v*x);return v;}
    function inv(x){const v=power(x,p-2);check(mod(v*x)===1);return v;}
    function mul(a,b){
        const r=Array(a.length+b.length-1).fill(0);
        a.forEach((v,i)=>b.forEach((w,j)=>r[i+j]=mod(r[i+j]+v*w)));
        return r;
    }
    const d5=x=>mod(132*power(x,5)-330*power(x,4)+300*power(x,3)-120*power(x,2)+20*x-1);
    const roots=Array.from({length:p},(_,i)=>i).filter(i=>d5(i)===0);
    check(roots.length===5&&mod(132)!==0);
    let count=0,prod=1;
    for(const a of roots)for(const e of roots)if(a!==e){
        const P=roots.filter(x=>x!==a&&x!==e).reduce((a,b)=>mul(a,[-b,1]),[1]);
        const f=mul(P,[0,-a,1]);
        check(f.length===6&&f[5]===1);
        const r=f.reduce((v,c,i)=>mod(v+mod(c*power(e,i+1))*inv(i+1)),0);
        check(r!==0);
        prod=mod(prod*r);count++;
    }
    check(count===20&&prod===expected[p]);
    console.log(p,"20 primitive checks:",prod);
}
