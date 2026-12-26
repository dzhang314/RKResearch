// node one-extra-clock.cjs Zhang10.txt
// Input: https://raw.githubusercontent.com/dzhang314/rktk/master/methods/Zhang10.txt
// Expected input SHA256: 9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879
// Exact interval certificate for a one-extra-stage quadrature-signal bound.
// All certification assertions precede conversion to floating point.
const {build: treeIntervals}=require("./interval.cjs");
const build=(x,delta)=>treeIntervals(x,delta,0,8);
const rows=["()","(())","(()()()()()()())","((()()()()()()))","(()()())","(((()())))","(()())","((()()))","(()()(((()()))))","(()()()()())","((()))","((((()()))))","(()(()()))","(((()()()()())))","((((()()()()))))"];
const ids=[2,9,10,13,14];
function check(x,delta=11){
const {Q,abs,max,gap,div,add,sub,mul,one,zero}=build(x,null), mag=v=>max(v.map(abs)), sum=a=>a.reduce(add,zero), dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i]))), num=v=>Number(v)/Number(Q);
const select=B=>rows.map(t=>B.W[B.T.findIndex(u=>u.name===t)]), B0=build(x,null), B1=build(x,delta), U=select(B1), n=15, J=Array.from({length:16},(_,i)=>i).filter(i=>i!==14);
const M=select(B0).map((r,i)=>[...J.map(j=>r[j]),...J.map((_,j)=>i===j?one:zero)]);
for(let j=0;j<n;j++){
 let k=j;for(let i=j+1;i<n;i++)if(gap(M[i][j])>gap(M[k][j]))k=i;
 [M[j],M[k]]=[M[k],M[j]];
 const p=M[j][j]; M[j]=M[j].map(v=>div(v,p));
 for(let i=0;i<n;i++)if(i!==j){const a=M[i][j];M[i]=M[i].map((v,l)=>sub(v,mul(a,M[j][l])));}
}
// Freeze any rational inverse approximation: only the residual test below is trusted.
const R=M.map(r=>r.slice(n).map(([a,b])=>{const h=(a+b)/2n;return [h,h]}));
const kRef=B0.A.map(()=>zero), V=[-999722261312325018n,3280604518472961n,6710317840371263n,-10268661046519206n,1000000000000000000n];
if(V.reduce((a,b)=>a+b,0n)!==0n)throw Error("zero sum");
ids.forEach((ix,j)=>{let v=V[j]*(Q/10n**18n);kRef[ix]=[v,v]});
const Err=R.map((r,i)=>J.map((j,l)=>sub(i===l?one:zero,dot(r,U.map(t=>t[j])))));
const norm=max(Err.map(r=>r.reduce((s,v)=>s+mag(v),0n)));
const res=U.map(r=>dot(r,kRef));
const rho=max(R.map(r=>mag(dot(r,res))));
if(norm>=Q)throw Error("not invertible");
const [_,eps]=div([rho,rho],[Q-norm,Q-norm]);
const C=B1.A.map(sum), al=B0.A[14].reduce(add,zero);
const c15max=max([mag(C[14]),mag(sub(one,C[14]))]);


const Rts=[0,68881,415585,301134,656345,683803,884965,1000000].map(q=>{const t=BigInt(q)*(Q/10n**6n);return [t,t]});
const F=t=>Rts.reduce((p,a)=>mul(p,sub(t,a)),one);
const st=sum(Rts), g1=t=>F(t);
// Use shared z symbol: split the z term to avoid interval dependency on subtract.
const g2a=t=>mul(F(t),add(t,st));
function B(g,slope){const Ga=g(al), F0=F(al);
 const m=C.map(t=>add([0n,mag(sub(g(t),Ga))],slope?[0n,mag(sub(F(t),F0))]:zero));
 const e1=J.reduce((s,j)=>s+m[j][1],0n), e2=sum(ids.map(j=>mul([0n,mag(kRef[j])],m[j])))[1];
 return mul([c15max,c15max],add([e2,e2],mul([eps,eps],[e1,e1])))[1];
}
const b9=B(g1,false), b10=B(g2a,true);
if(C[14][0] <= 0n ||C[14][1]>=Q) throw Error("clock range");
const b=x.slice(120).map(t=>{const mid=BigInt(t.replace(".",""))*10n**3n, radius=delta===null?0n:10n**BigInt(80-delta);return [mid-radius,mid+radius]});
const pow=(a,j)=>Array.from({length:j}).reduce(v=>mul(v,a),one);
const defect=sub(dot(b,C.map(t=>pow(t,10))),div(one,[11n*Q,11n*Q]));
if(delta===11){
 if(b9>=245n*(Q/10n**12n)||b10>=1270n*(Q/10n**12n))throw Error("obstruction bounds");
 if(defect[0]<=142n*(Q/10n**8n))throw Error("degree-ten defect bound");
 if(2n*defect[0]<=2230n*b10)throw Error("gain lower bound");
}
return {norm:num(norm),rho:num(rho),eps:num(eps),degree9:num(b9),degree10:num(b10),
degreeTenDefect:defect.map(num), gainLower:2*num(defect[0])/num(b10)};

}

if(require.main===module){
 const bytes=require("node:fs").readFileSync(process.argv[2]);
 const sha=require("node:crypto").createHash("sha256").update(bytes).digest("hex");
 if(sha!=="9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879")throw Error("unexpected coefficient file");
 const x=bytes.toString("utf8").trim().split(/\s+/);
 console.log(JSON.stringify(check(x,11),null,2));
}

