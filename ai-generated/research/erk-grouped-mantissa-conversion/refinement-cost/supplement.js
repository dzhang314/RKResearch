
const receipt={integerMinima:0,carryChecks:0,densityCases:0,prefixChecks:0,uniformWordChecks:0,reroundChecks:0,cloneCases:0,quotientChecks:0,treeChecks:0,absoluteChecks:0,conditioningChecks:0,boxChecks:0,strictExample:null,standardCosts:[]};
function greedyWords(d,k){check(dyadic(d),"greedy dyadic");let a=[],r=d;while(r[0]){const w=round(r,k,true);check(w[0]&&sgn(w)===sgn(d),"greedy sign");a.push(w);r=qs(r,w);}return a;}
function gcount(d,k){return greedyWords(d,k).length;}
function gInt(n,k){let c=0;while(n){const e=31-Math.clz32(n),l=Math.max(0,e-k+1);n=n&((1<<l)-1);c++;}return c;}
for(let k=1;k<=7;k++){
 const N=2048,coins=[];for(let n=1;n<=N;n++)if(gInt(n,k)===1)coins.push(n);
 const dp=new Uint16Array(N+1);for(let n=1;n<=N;n++){let best=n;for(const z of coins){if(z>n)break;best=Math.min(best,1+dp[n-z]);}dp[n]=best;check(best===gInt(n,k),"global integer minimum");check(best===gcount(q(n),k),"greedy integer words");receipt.integerMinima++;}
}
for(let k=1;k<=9;k++)for(let j=0;j<1200;j++){const d=qm(q(rnd(4096)),p2(rnd(41)-20)),z=qm(q(1+rnd((1<<k)-1)),p2(rnd(41)-20)),v=qa(d,z),words=greedyWords(v,k);
 check(qe(sumq(words),v)&&words.every(w=>qe(round(w,k,true),w)),"dyadic decomposition");check(words.length<=gcount(d,k)+1,"carry cover");receipt.carryChecks++;}
function cycleDensity(x,k){const f=qs(mant(x),q(1));let rem=f[0],den=f[1],skip=k-1,step=1,count=1,seen=new Map(),counts=[0,1];
 while(true){const key=rem+"/"+skip;if(seen.has(key)){const [a,c]=seen.get(key),len=step-a,inc=count-c;return {rate:q(inc,len),start:a,len,inc,counts,at:n=>{if(n<=step)return counts[n];const z=n-a,m=Math.floor(z/len),r=z%len;return counts[a]+m*inc+counts[a+r]-counts[a];}};}
 seen.set(key,[step,count]);rem*=2n;const bit=rem>=den;if(bit)rem-=den;if(skip)skip--;else if(bit){count++;skip=k-1;}step++;counts[step]=count;}
}
function oddDen(x){let d=x[1],v=0;while(d%2n===0n){d/=2n;v++;}return {d,v};}
const coeffs=[q(1,3),q(5,12),q(1,7),q(2,7),q(9,28),q(-13,20),q(17,33),q(3,31),q(57,64*13),q(5,127),q(7,11),q(31,17)];
for(const x0 of coeffs){const x=qab(x0),L=period([x]),{d,v}=oddDen(x),e=exponent(x),C=d.toString(2).length;
 for(const k of [2,3,4,7,11,24,53]){const cycle=cycleDensity(x,k);check(qc(cycle.rate,q(1,k+L-1))>=0&&qc(cycle.rate,q(1,k))<=0,"density bounds");
 if(L===2)check(qe(cycle.rate,q(1,2*Math.ceil(k/2))),"alternating density");
 for(const m of [1,2,7,24,53,101,257,513]){check(gcount(round(x,m,true),k)===cycle.at(m),"cycle prefix count");receipt.prefixChecks++;}
 for(const mul of [2,5,11,23]){const K=L*mul,m=K-C;if(m<Math.max(2,e+v+1))continue;const dK=qm(qs(q(1),p2(-K)),x),a=round(x,m,true),b=round(dK,m,true),g=gcount(dK,k),gp=cycle.at(m);check(qe(a,b),"common significant prefix");check(g>=gp&&g-gp<=Math.max(0,C+v+e+1),"bounded trailing count");receipt.prefixChecks++;}
 receipt.densityCases++;
 }}
// Arbitrary K, no period requirement: greedy leading chunks and uniform amplitude.
for(const x0 of coeffs.concat([q(19,64),q(-3,8),q(512,3)])){const e=exponent(x0);for(const k of [2,4,11,24])for(const K of [1,5,13,27,55]){
 const d=round(x0,K,true),r=qs(x0,d),a=greedyWords(d,k).concat(r[0]?[r]:[]);check(a.length<=Math.ceil(K/k)+1&&qe(sumq(a),x0),"uniform word budget");
 for(const bits of [k,k+1,k+7,k+31]){const agg=sumq(a.map(z=>round(z,bits)));check(qc(qab(qs(agg,x0)),p2(e-K-bits))<=0,"uniform amplitude");receipt.uniformWordChecks++;}
 }}
// Re-rounding exact contraction, including long dyadics and midpoint ties.
for(const x of coeffs.concat([q(3,2),q(7,4),q(31,16),q(-17,8),q(255,128),q(1)])){const L=period([x]);for(const m of [1,2,5]){const K=L*m,rho=p2(-K);for(let k=2;k<=32;k++){const a=qa(x,qm(rho,qs(round(x,k),x)));check(qe(round(a,k),round(x,k)),"reround contraction");receipt.reroundChecks++;}}}
function pieces(x,k,K,exact=true){if(!x[0])return[];if(dyadic(x))return greedyWords(x,k);
 const rho=p2(-K),lead=exact?qm(qs(q(1),rho),x):round(x,K,true),res=qs(x,lead);return greedyWords(lead,k).concat(res[0]?[res]:[]);}
function adapt(T,k,K,exact=true){const s=T.b.length,A=T.A.map(r=>r.map(x=>pieces(x,k,K,exact))),b=T.b.map(x=>pieces(x,k,K,exact)),M=Array(s).fill(1);
 for(let j=0;j<s;j++)M[j]=Math.max(1,b[j].length,...A.slice(j+1).map(r=>r[j].length));const off=[0];M.forEach(m=>off.push(off.at(-1)+m));const n=off.at(-1),N=zeros(Q,n),w=Array(n).fill(q(0)),cls=[];
 for(let i=0;i<s;i++)for(let a=0;a<M[i];a++){const r=off[i]+a;cls[r]=i;w[r]=b[i][a]??q(0);for(let j=0;j<i;j++)for(let c=0;c<M[j];c++)N[r][off[j]+c]=A[i][j][c]??q(0);}
 return{A:N,b:w,M,off,cls,words:b.reduce((z,p)=>z+p.length,0)+A.flat().reduce((z,p)=>z+p.length,0)};
}
function aggAdaptive(U){const s=U.M.length,A=zeros(Q,s),b=Array(s).fill(q(0));for(let i=0;i<s;i++){b[i]=sumq(U.b.slice(U.off[i],U.off[i+1]));for(let j=0;j<s;j++){A[i][j]=sumq(U.A[U.off[i]].slice(U.off[j],U.off[j+1]));for(let r=U.off[i]+1;r<U.off[i+1];r++)check(qe(A[i][j],sumq(U.A[r].slice(U.off[j],U.off[j+1]))),"adaptive identical aggregate");}}return{A,b};}
const methods=[
 ["Ralston2",table([[],[[2,3]]],[[1,4],[3,4]])],
 ["Heun2",table([[],[1]],[[1,2],[1,2]])],
 ["SSPRK3",table([[],[1],[[1,4],[1,4]]],[[1,6],[1,6],[2,3]])],
 ["classicalRK4",table([[],[[1,2]],[0,[1,2]],[0,0,1]],[[1,6],[1,3],[1,3],[1,6]])],
 ["3/8",table([[],[[1,3]],[[-1,3],1],[1,-1,1]],[[1,8],[3,8],[3,8],[1,8]])],
 ["signed mixed",table([[],[[5,7]],[[-2,5],[3,7]]],[[2,7],[9,28],[11,28]])]
];
for(const [name,T] of methods){
 const L=period(flat(T.A,T.b)),K=L*2,k=3,U=adapt(T,k,K),rho=p2(-K);check(eqT(aggAdaptive(U),T),"adaptive nominal");sameWeights(T,U);receipt.cloneCases++;
 for(const bits of [k,k+2,k+11,k+31]){const R={...U,...maps(U,x=>round(x,bits))},want=maps(T,x=>dyadic(x)?x:qa(x,qm(rho,qs(round(x,bits),x))));check(eqT(aggAdaptive(R),want),"adaptive rounded quotient");sameWeights(R,want);receipt.quotientChecks++;}
 const abs0=weights(maps(T,qab)),abs1=weights(maps(U,qab)),J=independentGrad(T),J1=independentGrad(U),positive=flat(T.A,T.b).every(x=>x[0]>=0n),F=weights(T),e=q(1,5);
 for(let i=0;i<ts.length;i++){check(qe(abs0[i],abs1[i]),"absolute unchanged");receipt.absoluteChecks++;const a=sumq(J[i].map(qab)),b=sumq(J1[i].map(qab)),upper=qm(q(ts[i].n),abs0[i]);check(qc(a,b)<=0&&qc(b,upper)<=0,"conditioning monotone/upper");if(positive)check(qe(a,b)&&qe(b,upper),"positive exact norm");receipt.conditioningChecks++;}
 for(let sample=0;sample<8;sample++){
  const mult=()=>qa(q(1),rnd(2)?e:qn(e)),D={A:T.A.map(r=>r.map(mult)),b:T.b.map(mult)},V={A:U.A.map((r,i)=>r.map((x,j)=>qm(x,D.A[U.cls[i]][U.cls[j]]))),b:U.b.map((x,i)=>qm(x,D.b[U.cls[i]]))},T0={A:T.A.map((r,i)=>r.map((x,j)=>qm(x,D.A[i][j]))),b:T.b.map((x,i)=>qm(x,D.b[i]))};sameWeights(V,T0);
  const R=maps(U,x=>qm(x,positive&&sample===0?qa(q(1),e):mult())),W=weights(R);for(let i=0;i<ts.length;i++){const err=qab(qs(W[i],F[i])),bound=qm(qs(pow(qa(q(1),e),ts[i].n),q(1)),abs0[i]);check(qc(err,bound)<=0,"absolute box bound");if(positive&&sample===0)check(qe(err,bound),"positive uniform exact");receipt.boxChecks++;}
 }
 if(name!=="signed mixed")for(const bits of [11,24,53]){const KK=L*Math.ceil(bits/L),U=adapt(T,bits,KK);receipt.standardCosts.push({method:name,q0:bits,K:KK,sourceStages:T.b.length,physicalStages:U.b.length,words:U.words,columnCopies:U.M});}
}
// Independent L1 can increase strictly while absolute weight is exactly unchanged.
{
 const T=table([[],[1],[[-1,2],1],[[3,2],-1]],[0,0,[1,2],[1,2]]),
 U=table([[],[1],[1],[[-1,2],1,0],[[3,2],0,-1]],[0,0,0,[1,2],[1,2]]);
 sameWeights(T,U);const i=ts.findIndex(t=>t.n===3&&t.cs.length===1),a=sumq(independentGrad(T)[i].map(qab)),b=sumq(independentGrad(U)[i].map(qab)),u=weights(maps(T,qab))[i];
 check(qe(a,q(12))&&qe(b,q(18))&&qe(u,q(6)),"strict sensitivity example");check(qe(u,weights(maps(U,qab))[i]),"strict abs invariant");receipt.strictExample={original:12,expanded:18,absoluteWeight:6};
}
console.log(JSON.stringify(receipt,null,2));
