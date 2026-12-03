for(const p of [653,1373]){
const m=x=>(x%p+p)%p, D=[-1,20,-120,300,-330,132],ev=(f,x)=>f.reduceRight((n,k)=>m(n*x+k),0);
const roots=Array.from({length:p},(_,i)=>i).filter(x=>!ev(D,x));let n=0,q=1,bad=[];
for(const a of roots)for(const b of roots)for(const c of roots)for(const d of roots)if(new Set([a,b,c,d]).size===4){
 const g=m(m(m(c-a)*m(2*c-b))*m(d*(d-b))-m(m(d-a)*m(2*d-b))*m(c*(c-b)));
 n++;if(!g)bad.push([a,b,c,d]);else q=m(q*g);
}const expected=p===653?629:1336;
if(roots.length!==5||roots.includes(0)||roots.includes(1)||n!==120||q!==expected||bad.length) throw Error("bad replay "+p);
console.log(JSON.stringify({p,roots,n,q,bad}));
}
