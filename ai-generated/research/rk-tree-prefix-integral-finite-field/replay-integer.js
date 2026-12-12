// Run with node. All arithmetic in the integral stage construction is exact BigInt.

function trial(P){
 const T=[{d:1,c:[]}];
 for(let d=2;d<=P;d++){let n=T.length;function rec(r,j,c){
 if(!r){T.push({d,c});return}
 for(let i=j;i<n&&T[i].d<=r;i++)rec(r-T[i].d,i,c.concat(i));
 }rec(d-1,0,[]);}
 const N=T.length, A=[],V=[],W=[];
 const sig=[],fac=[1n];
 for(let i=1;i<P;i++)fac.push(fac[i-1]*BigInt(i));
 const counts=t=>{const x={};for(let i of T[t].c)x[i]=(x[i]??0)+1;return Object.entries(x).map(([i,m])=>[Number(i),m])};
 function bin(x,m){let z=1n;for(let i=0;i<m;i++)z*=x-BigInt(i);if(z%fac[m])throw Error("integrality");return z/fac[m]}
 const dot=(r,s)=>r.reduce((z,x,i)=>z+x*s[i],0n);
 for(let t=0;t<N;t++){
 const D=T.findIndex(s=>s.d===T[t].d);
 const x=Array(D).fill(0n);for(let i of T[t].c)x[i]++;
 let a=Array(D).fill(0n);
 for(let j=D-1;j>=0;j--)a[j]=x[j]-a.slice(j+1).reduce((z,y,i)=>z+y*V[j+1+i][j],0n);
 A.push(a);
 const b=[],y=[],w=[],ay=[];
 for(let j=0;j<N;j++){b.push(counts(j).reduce((z,[i,m])=>z*bin(y[i],m),1n));y.push(dot(a,V.slice(0,D).map(r=>r[j])));
 w.push(T[j].c.reduce((z,i)=>z*ay[i],1n));ay.push(dot(a,W.slice(0,D).map(r=>r[j])));}
 for(let j=t;j<N;j++)if(b[j]!==BigInt(j===t))throw Error("triangular");
 V.push(b);W.push(w);
 sig.push(counts(t).reduce((z,[i,m])=>z*fac[m]*sig[i]**BigInt(m),1n));
 }
 // Right-eliminate normalized, lower-index columns from raw columns, yielding sigma(t)B_t.
 for(let j=0;j<N;j++){const coeff=[], vv=W.map(r=>r[j]);
 for(let i=0;i<=j;i++)coeff.push(vv[i]-dot(coeff,V[i].slice(0,i)));
 if(coeff[j]!==sig[j]||vv.some((w,i)=>dot(coeff,V[i].slice(0,j+1))!==w))throw Error("change of basis");
 }
 function rank(p){let m=BigInt(p),M=W.map(row=>row.map(x=>(x%m+m)%m)),r=0;
 for(let c=0;c<N;c++){
 let j=M.findIndex((row,i)=>i>=r&&row[c]);if(j<0)continue;[M[r],M[j]]=[M[j],M[r]];
 for(let i=r+1;i<N;i++){let u=M[i][c],v=M[r][c];if(u)for(let k=c;k<N;k++)M[i][k]=(v*M[i][k]-u*M[r][k])%m;}
 r++;
 }return r;}
 return {P,N,rank2:rank(2),rank3:rank(3),rank5:rank(5),maxCoef:String(A.flat().reduce((m,x)=>x>m?x:-x>m?-x:m,0n))};
}

for (let p=2;p<=8;p++) console.log(JSON.stringify(trial(p)));
