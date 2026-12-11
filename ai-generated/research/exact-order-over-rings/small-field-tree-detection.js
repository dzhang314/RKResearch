// Exact enumeration of explicit distinct rows over F2 and F3.
function scan(q,n) {
 const pw=Array.from({length:n+1},(_,i)=>q**i);
 const row=new Uint16Array(n); let count=0,best=0,wit=[];
 const N=pw[n], one=(N-1)/(q-1);
 const dig=Array.from({length:N},(_,v)=>Array.from({length:n},(_,i)=>Math.floor(v/pw[i])%q));
 const mul=Array.from({length:N},(_,a)=>Uint16Array.from({length:N},(_,b)=>dig[a].reduce((s,x,i)=>s+(x*dig[b][i]%q)*pw[i],0)));
 function grade(){
  const op=new Uint16Array(N);
  if(q===2) {
   for(let v=1;v<N;v++)for(let i=1;i<n;i++){let a=row[i]&v,s=0; while(a){s^=1;a&=a-1;} op[v]|=s<<i;}
  } else {
   for(let v=1;v<N;v++)for(let i=1;i<n;i++){let s=0;for(let j=0;j<i;j++)s+=dig[row[i]][j]*dig[v][j];op[v]+=(s%q)*pw[i];}
  }
  const b=[], red=new Uint16Array(n),seen=new Uint8Array(N),Q=[[one]];
  seen[one]=1;
  function add(v,g){
   if (!v || (seen[v]&&seen[v]<=g+1))return;
   seen[v]=g+1;(Q[g]??=[]).push(v);
  }
  for(let g=0;g<Q.length;g++)for(const v of Q[g]??[]){
   if(seen[v]!==g+1)continue;
   let w=v;
   for(let i=n-1;i>=0&&w;i--){
    const wi=dig[w][i]; if(!wi)continue;
    if(!red[i]){
     red[i]=w; if(b.length+1===n)return g+1;
     add(op[v],g+1);
     for(const [x,h] of b)add(mul[v][x],g+h);
     if(q!==2)add(mul[v][v],2*g);
     b.push([v,g]);break;
    }
    if(q===2)w^=red[i];
    else {
     const k=wi*dig[red[i]][i]%q;
     let t=0;for(let j=0;j<=i;j++)t+=((dig[w][j]+q-(k*dig[red[i]][j])%q)%q)*pw[j]; w=t;
    }
   }
  }
  throw Error("nonseparating distinct rows "+row);
 }
 function rec(i){
  if(i===n){count++;const g=grade();if(g>best){best=g;wit=Array.from(row);} return;}
  loop:for(let a=0;a<pw[i];a++){for(let j=0;j<i;j++)if(row[j]===a)continue loop;row[i]=a;rec(i+1);}
 }
 rec(1); return {q,n,count,best,witness:wit};
}

const expected={2:[1,2,3,4,6,8,10],3:[1,2,3,5,7]};
for (const q of [2,3]) {
  expected[q].forEach((g,i)=>{
    const item=scan(q,i+1);
    let want=1;
    for(let j=1;j<=i;j++)want*=q**j-j;
    if(item.best!==g||item.count!==want)throw Error(JSON.stringify(item));
    console.log(JSON.stringify({totalStages:i+2,...item}));
  });
}
