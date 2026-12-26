const {build}=require('./interval.cjs');const bytes=require('fs').readFileSync(process.argv[2]);if(require('crypto').createHash('sha256').update(bytes).digest('hex')!=='9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879')throw Error('input hash');const x=bytes.toString('utf8').trim().split(/\s+/);const names=["()","(())","(()())","((()))","(()()()())","(()()()()()())","((()()))","(()(()()))","(((()())))","((()()()()()))","(()(((()()))))","(()()())","(((()()()())))","((((()()))))"];
const B0=build(x,null,0,7),B=build(x,11,0,7),{Q,abs,gap,div,sub,mul,add,min,max,one,zero}=B,J=[...Array(16).keys()].filter(i=>i!==9&&i!==14),free=[9,14],U0=names.map(t=>B0.W[B0.T.findIndex(u=>u.name===t)]),U=names.map(t=>B.W[B.T.findIndex(u=>u.name===t)]),n=14;
const M=U0.map((r,i)=>[...J.map(j=>r[j]),...J.map((_,j)=>i===j?one:zero)]);
for(let j=0;j<n;j++){let k=j;for(let i=j+1;i<n;i++)if(gap(M[i][j])>gap(M[k][j]))k=i;[M[j],M[k]]=[M[k],M[j]];let p=M[j][j];M[j]=M[j].map(v=>div(v,p));for(let i=0;i<n;i++)if(i!==j){let a=M[i][j];M[i]=M[i].map((v,l)=>sub(v,mul(a,M[j][l])));}}
const midpoint=([a,b])=>{let m=(a+b)/2n;return [m,m]},R=M.map(r=>r.slice(n).map(midpoint)),sum=a=>a.reduce(add,zero),dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i]))),mag=v=>max(v.map(abs)),num=v=>Number(v)/Number(Q);
const E=R.map((r,i)=>J.map((j,l)=>sub(i===l?one:zero,dot(r,U.map(t=>t[j]))))),norm=max(E.map(r=>r.reduce((a,v)=>a+mag(v),0n)));if(norm>=Q)throw Error('inverse residual');
const K0=free.map(f=>{let k=R.map(r=>midpoint(sub(zero,dot(r,U0.map(t=>t[f])))));return [...Array(16).keys()].map(i=>i===f?one:free.includes(i)?zero:k[J.indexOf(i)]);});
const eps=K0.map(k=>{let r=U.map(row=>dot(row,k)),rho=max(R.map(row=>mag(dot(row,r))));return div([rho,rho],[Q-norm,Q-norm])[1]});
const C=B.A.map(sum);const rts=[0,68881,415585,301134,656345,683803,884965].map(q=>{let t=BigInt(q)*Q/1000000n;return [t,t]});const F=t=>rts.reduce((p,a)=>mul(p,sub(t,a)),one),st=sum(rts),G=t=>mul(F(t),add(t,st));
function moment(k,e,f){let m=dot(k,C.map(f)),ed=mul([e,e],[J.reduce((a,j)=>a+mag(f(C[j])),0n),J.reduce((a,j)=>a+mag(f(C[j])),0n)])[1];return [m[0]-ed,m[1]+ed]}
const M7=K0.map((k,i)=>moment(k,eps[i],F)),M8=K0.map((k,i)=>moment(k,eps[i],G));console.log({norm:num(norm),eps:eps.map(num),M7:M7.map(v=>v.map(num)),M8:M8.map(v=>v.map(num)),K0:K0.map(k=>k.map(v=>num(v[0])))});
const K=K0.map((k,i)=>k.map((v,j)=>J.includes(j)?[v[0]-eps[i],v[1]+eps[i]]:v));
const idx=[5,9,10,12,13],N=128n;let worst=0n;
for(let i=0n;i<N;i++)for(let j=i;j<N;j++){
 const z=[i*Q/N,(i+1n)*Q/N],w=[j*Q/N,(j+1n)*Q/N],zw=add(z,w),S=M8.map((m,l)=>add(m,mul(zw,M7[l]))),P=C.map(c=>mul(sub(c,z),sub(c,w)));let bs=Q;
 for(const k of idx){const a=div(S[0],K[0][k]), b=sub(S[1],mul(a,K[1][k])),d=mul(a,P[k]),e=mul(b,P[14]),span=max([0n,d[1],e[1]])-min([0n,d[0],e[0]]);bs=min([bs,(span+1n)/2n]);}
 worst=max([worst,bs]);
}
console.log('signal bound',num(worst),'gain lower',1.42e-6/num(worst));
if(worst>=227n*Q/10n**9n)throw Error('signal bound');
