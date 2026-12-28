#!/usr/bin/env node
// Generate the correction using exact rational automatic differentiation and elimination.
console.log(JSON.stringify((function(){
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a}
function f(a,b=1n){let g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]}
let F=x=>{let [a,b]=String(x).split('/');return f(BigInt(a),b?BigInt(b):1n)},Z=F(0),O=F(1),add=(a,b)=>f(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],div=(a,b)=>f(a[0]*b[1],a[1]*b[0]),str=a=>a[0]+(a[1]===1n?"":"/"+a[1]);
let trees=[[],[[]]];for(let p=2;p<=9;p++){let bank=[];for(let j=1;j<p;j++)for(let t of trees[j])bank.push([j,t]);let out=[];function c(n,i,z){if(n===0){out.push(z);return}for(let j=i;j<bank.length&&bank[j][0]<=n;j++)c(n-bank[j][0],j,[...z,bank[j][1]])}c(p-1,0,[]);trees.push(out)}
let specs=[["Euler",1,[[]],[1]],["Heun2",2,[[],[1]],["1/2","1/2"]],["Kutta3",3,[[],["1/2"],[-1,2]],["1/6","2/3","1/6"]],["RK4",4,[[],["1/2"],[0,"1/2"],[0,0,1]],["1/6","1/3","1/3","1/6"]],["3/8",4,[[],["1/3"],["-1/3",1],[1,-1,1]],["1/8","3/8","3/8","1/8"]],["Butcher65",5,[[],["1/4"],["1/8","1/8"],[0,0,"1/2"],["3/16","-3/8","3/8","9/16"],["-3/7","8/7","6/7","-12/7","8/7"]],["7/90",0,"16/45","2/15","16/45","7/90"]],["Cash-Karp",5,[[],["1/5"],["3/40","9/40"],["3/10","-9/10","6/5"],["-11/54","5/2","-70/27","35/27"],["1631/55296","175/512","575/13824","44275/110592","253/4096"]],["37/378",0,"250/621","125/594",0,"512/1771"]],["Fehlberg",5,[[],["1/4"],["3/32","9/32"],["1932/2197","-7200/2197","7296/2197"],["439/216",-8,"3680/513","-845/4104"],["-8/27",2,"-3544/2565","1859/4104","-11/40"]],["16/135",0,"6656/12825","28561/56430","-9/50","2/55"]],["Butcher7",6,[[],["1/3"],[0,"2/3"],["1/12","1/3","-1/12"],["-1/16","9/8","-3/16","-3/8"],[0,"9/8","-3/8","-3/4","1/2"],["9/44","-9/11","63/44","18/11",0,"-16/11"]],["11/120",0,"27/40","27/40","-4/15","-4/15","11/120"]],["RKResearch9",7,[[],["1905913800/11435482800"],["0/11435482800","3811827600/11435482800"],["1429435350/11435482800","0/11435482800","4288306050/11435482800"],["1429435350/11435482800","0/11435482800","2144153025/11435482800","-714717675/11435482800"],["731870899200/11435482800","0/11435482800","5420418847200/11435482800","-1006322486400/11435482800","-5123096294400/11435482800"],["1776499900/11435482800","0/11435482800","5505973200/11435482800","-1317668800/11435482800","-2151296000/11435482800","-1680700/11435482800"],["1608261480/11435482800","0/11435482800","3800714400/11435482800","-1019511360/11435482800","-1022077440/11435482800","-903960/11435482800","-99202320/11435482800"],["14853421548/11435482800","0/11435482800","29732255280/11435482800","88163337024/11435482800","-1068299172864/11435482800","-7865676/11435482800","-1086828285312/11435482800","2033821792800/11435482800"]],["2001209490/11435482800","0/11435482800","0/11435482800","27783987840/11435482800","-167284776960/11435482800","-1512630/11435482800","-208411674030/11435482800","355918813740/11435482800","1429435350/11435482800"]],["RKResearch11",8,[[],["93350880/746807040"],["0/746807040","186701760/746807040"],["373403520/746807040","-746807040/746807040","746807040/746807040"],["62233920/746807040","0/746807040","248935680/746807040","62233920/746807040"],["76930560/746807040","0/746807040","150958080/746807040","-133622784/746807040","119107584/746807040"],["62233920/746807040","0/746807040","-73684961280/746807040","-165364416000/746807040","155904860160/746807040","82335476160/746807040"],["-49787136000/746807040","0/746807040","768713379840/746807040","-101708006400/746807040","172405739520/746807040","-788794191360/746807040","663828480/746807040"],["168143040/746807040","0/746807040","-528353280/746807040","296317440/746807040","0/746807040","598631040/746807040","-2004480/746807040","699840/746807040"],["534822750/746807040","0/746807040","248935680/746807040","62233920/746807040","1867017600/746807040","-1667674575/746807040","-9724050/746807040","4862025/746807040","-667069830/746807040"],["-237081600/746807040","0/746807040","2181150720/746807040","-854171136/746807040","351031296/746807040","-1282710240/746807040","5268480/746807040","-1042720/746807040","752953600/746807040","-168591360/746807040"]],["65345616/746807040","0/746807040","0/746807040","0/746807040","0/746807040","322828856/746807040","-19208/746807040","-19208/746807040","322828856/746807040","-29503488/746807040","65345616/746807040"]]];
let out=[];
specs.push(["RKR6p5",5,[[],["1/2"],["1/4","1/4"],["2/9",0,"1/9"],["-5/18","-5/36",0,"5/4"],["27/5",2,-1,-9,"18/5"]],["8/75",0,"1/15","9/20","9/25","1/60"]],["RKR7p6",6,[[],[320],[0,640],[80,320,-80],[1680,-8640,2160,5760],[-45,1080,-135,-405,-15],[-15600,77760,2160,-31680,-960,-30720]].map(r=>r.map(x=>x+"/960")),[88,0,648,648,80,-512,8].map(x=>x+"/960")]);
for(let [name,p,aa,bb] of specs.filter(s=>/^(RKR[67]p|RKResearch)/.test(s[0]))){
 let n=bb.length, A=aa.map(row=>Array.from({length:n},(_,j)=>F(row[j]??0))),b=bb.map(F),ids=aa.flatMap((row,i)=>row.map((_,j)=>[i,j]));ids.push(...bb.map((_,j)=>[n,j]));let dim=ids.length;
 function ev(t,D,e){let w=Array(n).fill(O),g=Array(n).fill(Z);for(let child of t){let [a,v]=ev(child,D,e);let a0=A.map(row=>row.reduce((s,x,j)=>add(s,mul(x,a[j])),Z));let a1=A.map((row,i)=>row.reduce((s,x,j)=>add(s,add(mul(x,v[j]),mul(D[i][j],a[j]))),Z));g=g.map((x,i)=>add(mul(x,a0[i]),mul(w[i],a1[i])));w=w.map((x,i)=>mul(x,a0[i]));}return [w,g]}
 function def(t,D,e){let [w,g]=ev(t,D,e);return b.reduce((s,x,i)=>[add(s[0],mul(x,w[i])),add(s[1],add(mul(x,g[i]),mul(w[i],e[i])))],[Z,Z])}
 function seed(){return [A.map(row=>row.map(()=>Z)),b.map(()=>Z)]}
 let vars=ids.map(([i,j])=>{let [D,e]=seed();if(i<n)D[i][j]=O;else e[j]=O;return [D,e]});let sd=seed();sd[0].forEach((row,i)=>row[i]=O);
 let tree=trees.slice(1,p+1).flat(),count=tree.length;function dens(t){let n=1,v=1n;for(let child of t){let [m,u]=dens(child);n+=m;v*=u}return[n,BigInt(n)*v]}
 let raw=tree.map(t=>{let [c,k]=def(t,...sd);if(str(c)!==str(div(O,f(dens(t)[1]))))throw "bad seed "+name;return [...vars.map(v=>def(t,...v)[1]),neg(k)]});let mat=raw.map(row=>row.slice());let piv=[],ix=0;
 for(let j=0;j<dim;j++){let r=mat.findIndex((row,i)=>i>=ix&&row[j][0]);if(r<0)continue;[mat[ix],mat[r]]=[mat[r],mat[ix]];let a=mat[ix][j];mat[ix]=mat[ix].map(x=>div(x,a));for(let i=0;i<count;i++)if(i!==ix&&mat[i][j][0]){let c=mat[i][j];mat[i]=mat[i].map((x,k)=>add(x,neg(mul(c,mat[ix][k]))));}piv.push(j);ix++;}
 let obstruction=mat.slice(ix).some(row=>row[dim][0]!==0n);
// Eliminate over each Z_(q), then combine rational solutions using Bezout.
 function strip(i){let x=i;for(let k=2n;k<=BigInt(p);k++)while(x%k===0n)x/=k;return x}
 let base=aa.flat().concat(bb).map(F).map(x=>strip(x[1])).reduce((x,y)=>x*y/gcd(x,y),1n);
 function lcm(x,y){return x*y/gcd(x,y)}
 function den(sol){return sol.reduce((m,x)=>lcm(m,strip(x[1])),1n)}
 if(base!==1n){out.push({name,base:String(base)});continue}
 if(obstruction)throw "not rationally soluble";
 let ans=Array(dim).fill(Z);for(let k=0;k<piv.length;k++)ans[piv[k]]=mat[k][dim];
 let bad=den(ans), start=bad, primes=[], tmp=bad,pstats=[];
 for(let q=2n;q*q<=tmp;q++)if(tmp%q===0n){primes.push(q);while(tmp%q===0n)tmp/=q}if(tmp>1n)primes.push(tmp);
 for(let q of primes){
  let local=raw.map(row=>row.slice()), y=[], seen=new Set(), jx=0;
  function v(x){if(!x[0])return Infinity;let a=x[0],b=x[1],j=0;while(a%q===0n){j++;a/=q}while(b%q===0n){j--;b/=q}return j}
  while(jx<count){
   let low=Infinity, ri=-1,cj=-1;
   outer:for(let i=jx;i<count;i++)for(let j=0;j<dim;j++)if(!seen.has(j)){let k=v(local[i][j]);if(k<low){low=k;ri=i;cj=j;if(!k)break outer}}
   if(ri<0)break;
   [local[jx],local[ri]]=[local[ri],local[jx]];
   local[jx]=local[jx].map(x=>div(x,local[jx][cj]));
   if(v(local[jx][dim])<0)break;
   for(let i=jx+1;i<count;i++)if(local[i][cj][0]){let c=local[i][cj];local[i]=local[i].map((x,k)=>add(x,neg(mul(c,local[jx][k]))))}
   y.push(cj);seen.add(cj);jx++;
  }
  let solb=Array(dim).fill(Z);let fail=local.slice(jx).some(row=>row[dim][0]);if(fail){pstats.push([String(q),"no local solution",jx]);continue}
  for(let i=jx-1;i>=0;i--)solb[y[i]]=local[i].slice(0,dim).reduce((s,x,j)=>add(s,neg(mul(x,solb[j]))),local[i][dim]);
  if(solb.some(x=>v(x)<0))throw "not local";
  if(raw.some(row=>row.slice(0,dim).reduce((s,x,j)=>add(s,mul(x,solb[j])),neg(row[dim]))[0]))throw "not solution";
  let d=den(solb), g=gcd(bad,d);
  function eg(a,b){if(b===0n)return [1n,0n];let [x,y]=eg(b,a%b);return [y,x-(a/b)*y]}
  let [u,w]=eg(bad,d);ans=ans.map((x,j)=>div(add(mul(x,f(u*bad)),mul(solb[j],f(w*d))),f(g)));bad=den(ans);pstats.push([String(q),"solved",String(bad)]);
 }
 let [D,e]=sd;for(let k=0;k<dim;k++){let [i,j]=ids[k];if(i<n)D[i][j]=ans[k];else e[j]=ans[k]}
 if(tree.some(t=>def(t,D,e)[1][0]))throw "failed";
 out.push({name,p,n,count,rank:ix,start:String(start),bad:String(bad),pstats,sol:[D.map((v,i)=>v.slice(0,i+1).map(str)),e.map(str)]});
}
return out;
})(),null,2));
