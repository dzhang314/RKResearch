"use strict";

// All calculations are bounded exact integers reduced in the base field.
function check(x,why){if(!x)throw new Error(why);}
function audit(p){
    const mod=x=>((x%p)+p)%p;
    const pow=(a,n)=>{let r=1;for(let j=0;j<n;j++)r=mod(r*a);return r;};
    const inv=x=>{const z=pow(mod(x),p-2);check(mod(z*x)===1,"nonunit");return z;};
    const div=(a,b)=>mod(mod(a)*inv(b));
    const H=x=>mod(pow(x,2)*(2-x)), Wh=x=>div(pow(x,2)*(x-1)*(3*x-7),3);
    const W0=x=>div(-pow(x,3)*mod(3*x*x-15*x+20),12);
    const d5=x=>mod(132*pow(x,5)-330*pow(x,4)+300*pow(x,3)-120*pow(x,2)+20*x-1);
    const roots=Array.from({length:p},(_,x)=>x).filter(x=>d5(x)===0);
    check(roots.length===5&&132%p!==0,"fixed root split");
    const det=m=>{
        if(m.length===0)return 1;
        return mod(m[0].reduce((r,v,j)=>mod(r+(j%2?-1:1)*v*
            det(m.slice(1).map(row=>row.filter((_,i)=>i!==j)))),0));
    };
    const rows=[];
    for(const a of roots)for(const e of roots)if(a!==e){
        const t=div(e,2), alpha=div(a,t), beta=roots.filter(x=>x!==a&&x!==e).map(x=>div(x,t));
        const B0=x=>mod(mod((x-1)*(x-2))*(x-alpha));
        const b1=mod(-2*alpha), b2=mod(3*alpha+2), b3=mod(-alpha-3);
        const E7v=div(4*(alpha+2),5), E7w=div(-alpha-3,5);
        function read(z){
            const m1=div(pow(z,2),2),m2=div(pow(z,3),3),m3=div(pow(z,4),4);
            const m4=mod(-b1*m1-b2*m2-b3*m3);
            const m5=mod(-b1*m2-b2*m3-b3*m4);
            const W=mod(pow(z,5)-5*m4), correction=mod(W-W0(z));
            return [W,[
                mod(-m5+2*m4+4*m3-8*m2+correction*E7v),
                mod(m4-div(11*m3,3)+3*m2+correction*E7w),
                mod(m5-div(pow(z,6),6))
            ]];
        }
        const [Wa,Ga]=read(alpha);
        check(Wa===W0(alpha),"template a read");
        const r=Ga.map(x=>div(x,Wa));
        check(mod(-r[0]+r[1]-6*r[2]-alpha-1)===0,"combination ratio");
        const ns=[[],[],[]];
        for(const b of beta){
            const [w,g]=read(b), h=g.map((x,j)=>mod(x-r[j]*w));
            check(mod(-h[0]+h[1]-6*h[2]-(b-alpha)*w)===0,"combined template");
            for(let j=0;j<3;j++)ns[j].push(div(h[j],B0(b)));
        }
        const A=ns.map(row=>{
            const c=[0,0,0];
            for(let j=0;j<beta.length;j++){
                const u=beta[j], [v,w]=beta.filter((_,k)=>j!==k);
                const z=div(row[j],mod(mod(u*(u-v))*(u-w)));
                c[2]=mod(c[2]+z);
                c[1]=mod(c[1]-z*(v+w));
                c[0]=mod(c[0]+mod(z*v)*w);
            }
            return c;
        });
        const f=A[2],g=A[0].map((x,j)=>mod(x-A[1][j]));
        const syl=det([[f[2],f[1],f[0],0],[0,f[2],f[1],f[0]],
            [g[2],g[1],g[0],0],[0,g[2],g[1],g[0]]]);
        const coeff=[0,b1,b2,b3,1];
        const prim=(z,shift)=>coeff.reduce((a,x,j)=>mod(a+div(x*pow(z,j+shift+1),j+shift+1)),0);
        const e0=prim(2,0), e1=mod(prim(2,1)-2*e0);
        const checks=[det(ns),e0,e1,...beta.map(b=>prim(b,0)),f[2],g[2],syl,t,alpha,mod(alpha-1),
            mod(alpha-2),Wa];
        check(checks.every(x=>x!==0),"vanishing guard at "+[p,a,e,checks]);
        rows.push(checks);
    }
    check(rows.length===20,"orientation count");
    return rows[0].map((_,j)=>rows.reduce((r,row)=>mod(r*row[j]),1));
}
const expected={
    653:[231,236,444,373,3,380,532,323,83,619,511,122,178,38],
    787:[63,661,197,2,677,208,666,651,683,97,292,461,237,523]
};
for(const s of Object.keys(expected)) {
    const p=Number(s), checks=audit(p);
    check(checks.join(",")===expected[p].join(","),"checksum mismatch");
    console.log(p,"20 ordered orientations:",checks.join(" "));
}
