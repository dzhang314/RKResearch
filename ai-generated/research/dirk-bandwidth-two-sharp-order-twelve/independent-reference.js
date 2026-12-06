const CERT=require('./reference-certificate.json');
const B=12n,g=11;
let T=[{ord:1,ch:[],gam:1n}];
for(let n=2;n<=12;n++){let lim=T.length;function rec(r,j,c,f){if(!r){T.push({ord:n,ch:c.slice(),gam:BigInt(n)*f});return;}for(let i=j;i<lim&&T[i].ord<=r;i++){c.push(i);rec(r-T[i].ord,i,c,f*T[i].gam);c.pop();}}rec(n-1,0,[],1n);}
const U=T.map((t,i)=>t.ord===12?i:-1).filter(i=>i>=0);
const R=[144,147,162,165,289,292,298,301,302,354,355,398,401,406,407,721,725,726,747,748,751,756,757,765,766,769,890,891,894,895,946,1843,1844,1845,1848,1853,1854,1857,1858,1909,1910,1911,1954,1957,1962,1963,2276,2279,2284,2285,2294,2297,2427,2428].map(i=>U[i]);
const pow=Array.from({length:6*g+3},(_,i)=>B**BigInt(i));
let sums=R.map(()=>0n),nt=0,checks=0,visited=0;
for(let [s,lam] of CERT.terms){
  let target=BigInt(s),lamInt=BigInt(lam);
  let decodeMemo=new Map, subMemo=new Map, treeMemo=new Map, extMemo=new Map, prodMemo=new Map;
  function dec(m){
    if(decodeMemo.has(m))return decodeMemo.get(m);
    let v=[],q=m,j=0,deg=0,diag=0;
    while(q){let e=Number(q%B);if(e){v.push([j,e]);deg+=e;if(j%3===0)diag+=e;}q/=B;j++;}
    let ans={v,deg,diag};decodeMemo.set(m,ans);return ans;
  }
  function subs(m,n){
    let key=m+":"+n;if(subMemo.has(key))return subMemo.get(key);
    if(n===0)return[0n];let d=dec(m);if(n===d.deg)return[m];if(n>d.deg)return[];
    let res=[],a=d.v;
    function visit(i,r,z){
      if(r===0){res.push(z);return;}
      if(i===a.length)return;
      let [j,e]=a[i];for(let v=0;v<=Math.min(e,r);v++)visit(i+1,r-v,z+BigInt(v)*pow[j]);
    }
    visit(0,n,0n);subMemo.set(key,res);return res;
  }
  function coef(t,d,m){
    if(dec(m).deg!==T[t].ord-1)return 0;
    if(m===0n)return T[t].ord===1?1:0;
    if(d>2*g||m%pow[3*d]!==0n)return 0;
    let key=t+":"+d+":"+m;if(treeMemo.has(key))return treeMemo.get(key);
    let v=prodcoef(t,0,d,m);treeMemo.set(key,v);return v;
  }
  function ext(t,d,m){
    if(dec(m).deg!==T[t].ord)return 0;
    let key=t+":"+d+":"+m;if(extMemo.has(key))return extMemo.get(key);
    let v=0;
    for(let h=0;h<=2;h++)if(d+h<=2*g){
      let u=pow[3*d+h];
      if((m/u)%B>0n)v+=coef(t,d+h,m-u);
    }
    extMemo.set(key,v);return v;
  }
  function prodcoef(t,j,d,m){
    let cs=T[t].ch;if(j===cs.length)return m===0n?1:0;
    if(j===cs.length-1)return ext(cs[j],d,m);
    let key=t+":"+j+":"+d+":"+m;if(prodMemo.has(key))return prodMemo.get(key);
    let v=0;
    for(let q of subs(m,T[cs[j]].ord)){
      let a=ext(cs[j],d,q);
      if(a)v+=a*prodcoef(t,j+1,d,m-q);
    }
    prodMemo.set(key,v);return v;
  }
  let d=dec(target);if(d.deg!==11||d.diag>1)throw Error("invalid key");
  for(let i=0;i<R.length;i++){sums[i]+=lamInt*BigInt(coef(R[i],0,target));checks++;}
  visited+=treeMemo.size+extMemo.size+prodMemo.size;nt++;
}
let scale=BigInt(CERT.scale);
for(let i=0;i<R.length;i++){let F=T[R[i]].gam/12n;if(scale%F!==0n||sums[i]!==scale/F)throw Error("reference row mismatch "+i);}
console.log(JSON.stringify({trees:T.length,order12:U.length,residual:R.length,terms:nt,coefficientChecks:checks,memoStates:visited,errors:[]}));
