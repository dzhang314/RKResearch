"use strict";

// Fixed-root replay using exact bounded integer arithmetic.
function assert(ok) {
    if (!ok) throw new Error("fixed-half-clock gate failed");
}
const expected = {653:[10,647,6,557], 787:[247,668,708,753]};
for (const s of Object.keys(expected)) {
    const p=Number(s), mod=x=>((x%p)+p)%p;
    function power(x,n) {
        let r=1;
        for (let j=0;j<n;j++) r=mod(r*x);
        return r;
    }
    const d5=x=>mod(132*power(x,5)-330*power(x,4)+300*power(x,3)-120*power(x,2)+20*x-1);
    const roots=Array.from({length:p},(_,x)=>x).filter(x=>d5(x)===0);
    assert(roots.length===5 && mod(132)!==0);
    const checks=[1,1,1,1];
    let count=0;
    for (const a of roots) for (const e of roots) if (a!==e) {
        count++;
        const other=roots.filter(x=>x!==a && x!==e);
        const [x,y,z]=other, P=t=>other.reduce((r,b)=>mod(r*(t-b)),1);
        const s1=mod(x+y+z),s2=mod(x*y+x*z+y*z),s3=mod(mod(x*y)*z);
        const t=mod(e*((p+1)/2));
        const ca=mod(power(t,3)*P(a)-mod(P(t)*power(a,2))*mod(2*t-a));
        const f4=mod(12*power(t,3)-8*mod(s1*power(t,2))+6*mod(s2*t)-5*s3);
        const f5=mod(20*power(t,3)-8*mod(s1*power(t,2))+3*mod(s2*t)-s3);
        assert(f4===mod(P(2*t)+4*P(t)));
        assert(f5===mod(2*P(2*t)+4*power(t,3)-mod(t*s2)+s3));
        [mod(e-2*a),f4,ca,f5].forEach((v,j)=>{
            assert(v!==0);
            checks[j]=mod(checks[j]*v);
        });
    }
    assert(count===20 && checks.join(",")===expected[p].join(","));
    console.log(p,"20 ordered pairs:",checks.join(" "));
}
