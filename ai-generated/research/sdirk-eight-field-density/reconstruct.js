function arithmetic(p){
 const mod=x=>((x%p)+p)%p;
 const inverse=Array(p).fill(0);
 for(let i=1;i<p;i++){
   let a=p,b=i,u=0,v=1;
   while(b){let q=Math.floor(a/b);[a,b,u,v]=[b,a-q*b,v,u-q*v];}
   if(a===1)inverse[i]=mod(u);
 }
 const div=(a,b)=>{const z=inverse[mod(b)];if(!z)throw Error("nonunit denominator");return mod(mod(a)*z);};
 const sum=xs=>xs.reduce((a,b)=>mod(a+b),0);
 const dot=(a,b)=>sum(a.map((x,i)=>mod(x*b[i])));
 const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+(b[i]??0)));
 const scale=(a,k)=>a.map(x=>mod(x*k));
 const minus=(a,b)=>plus(a,scale(b,-1));
 const mul=(a,b)=>a.reduce((v,x,i)=>plus(v,[...Array(i).fill(0),...scale(b,x)]),[]);
 const nd=z=>z.reduce((v,x)=>mul(v,[-x,1]),[1]);
 const value=(q,x)=>q.reduceRight((v,c)=>mod(v*x+c),0);
 const J=q=>[0,...q.map((x,i)=>div(x,i+1))];
 const at=(q,x)=>scale(q,div(1,value(q,x)));
 const lagrange=(xs,i)=>at(nd(xs.filter((_,j)=>j!==i)),xs[i]);
 const eye=(n,j)=>Array.from({length:n},(_,i)=>+(i===j));
 const matrix=(n,action)=>{const columns=Array.from({length:n},(_,j)=>action(eye(n,j)));return columns[0].map((_,i)=>columns.map(col=>col[i]));};
 const apply=(A,x)=>A.map(row=>dot(row,x));
 return {mod,div,sum,dot,plus,scale,minus,mul,nd,value,J,at,lagrange,eye,matrix,apply};
}
function rootGates(p,s,t,c){
 const {mod,div,nd,J,value}=arithmetic(p);
 const a=div(1+s,2), z=mod(a+s), q=nd([a,s,t,1]);
 const avg=poly=>div(value(J(poly),z),z);
 const u=Array.from({length:4},(_,j)=>avg([...Array(j).fill(0),...q]));
 const D=mod(u[0]*u[2]-u[1]*u[1]);
 const b1=div(u[1]*u[2]-u[0]*u[3],D), b0=div(u[1]*u[3]-u[2]*u[2],D);
 return {a,z,b1,b0,gates:[mod(s**3-9*s*s+18*s-6),mod(t*t-(s+3)*t+s),mod(c*c+b1*c+b0)]};
}
function tableau(p,s,t,c){
 const F=arithmetic(p), {mod,div,sum,plus,scale,minus,mul,nd,value,J,at,lagrange,matrix,apply}=F;
 const {a,z,b1,gates}=rootGates(p,s,t,c);
 if(gates.some(Boolean))throw Error("root gate");
 const avg=q=>div(value(J(q),z),z);
 const bStar=mod(-b1-c), g=div(1,z), half=div(1,2), h=mod(a-1), g1=mod(half+h-div(h*h,2));
 const eta=mod(2*g1), Bs=mod((1-s)*(3-s)), r=div(s,3);
 const J0=nd([s,t,1]), L=mul(nd([a,c]),minus(J(J0),J0));
 const m0=avg(L), m1=avg([0,...L]), selector=u=>mod(mod(u-z+c)*mod(m0*(z-u)-m1));
 const cal=mod(eta*Bs-3*(Bs-1-eta));
 const Ld=u=>mod((Bs-1)*(u-1)-eta*(u+1-2*s));
 const affine=u=>mod(div(Ld(u)*selector(r),(1-r)*(a-r))-div(cal,3)*
   div(div((u-a)*selector(1),1-r)-div((u-1)*selector(a),a-r),1-a));
 const d=div(-affine(0),affine(1)-affine(0)), gd=div(div(eta,2)*mod(d-s)*mod(d*d-(s+3)*d+s),Ld(d));
 const Ud=mod(gd-d+div(d*d,2)), Vd=mod(div(2,3)*mod(1+d+div(d-1,eta))*gd-d*d+div(d**3,3));
 const early=[1,a,s], v=div(2,h-2);
 const V=[ [1,0,0,0], [h,1,0,0], [mod(2*h-v),v,1,0] ];
 const cards=early.map((_,i)=>lagrange(early,i));
 const lastF=[...cards.map(q=>mod(q[0]*(d-1)+q[1]*Ud+q[2]*Vd)),1];
 const lastR=[...cards.map(q=>mod(value(J(q),t)-value(q,t))),1];
 const G=[...V,lastF].map(row=>scale(row,g)), R=[...V,lastR].map(row=>scale(row,g));
 const projection=(w,delta)=>{
   const nodes=scale([...early,w],g), defects=scale([half,g1,0,delta],mod(g*g));
   const basis=nodes.slice(0,3).map((_,i)=>lagrange(nodes.slice(0,3),i));
   const interp=values=>basis.reduce((q,P,i)=>plus(q,scale(P,values[i])),[]);
   const defectPoly=interp(defects), pivot=mod(defects[3]-value(defectPoly,nodes[3]));
   return values=>{
     const q=interp(values);
     return minus(q,scale(defectPoly,div(values[3]-value(q,nodes[3]),pivot)));
   };
 };
 const pf=projection(d,gd), pr=projection(t,0);
 const y=scale([1,a,s,t,bStar,c],g), x=y.map(v=>mod(1-v));
 const W=y.map((_,i)=>value(J(lagrange(y,i)),1));
 const ru=nd([x[1],x[4],x[5]]), ta=div((d-a)*gd,(a-1)*half), tb=div(-(d-1)*gd,(a-1)*g1);
 const clean=P=>mod(ta*value(P,g)+tb*value(P,mod(g*a))+value(P,mod(g*d)));
 const hf=[at(nd([x[1],x[5]]),x[4]),at(nd([x[1],x[4]]),x[5])]
   .map(P=>minus(P,scale(ru,div(clean(P),clean(ru)))));
 const kr=[at(nd([y[2],y[3],y[4]]),y[0]),at(nd([y[2],y[3],y[0]]),y[4])];
 const pairing=(H,K)=>sum(W.map((w,i)=>mod(mod(w*value(H,x[i]))*
   mod(value(J(K),y[i])-g*value(K,y[i])))));
 const t40=div(pairing(hf[0],kr[0]),W[4]),t50=div(pairing(hf[1],kr[0]),W[5]),t54=div(pairing(hf[1],kr[1]),W[5]);
 const site=[1,5,4,0,3,2,1,0], w=site.map((i,j)=>mod(W[i]*([0,3,6,7].includes(j)?half:1)));
 const Lmat=matrix(8,v=>{
   const old=[v[7],v[6],v[5],v[4]], O=apply(R,old), P=pr(old);
   const C=[div(v[3]+v[7],2),div(v[0]+v[6],2),v[5],v[4],v[2],v[1]];
   const E=y.map((node,i)=>mod(C[i]-value(P,node)));
   const U=y.map((node,i)=>mod(value(J(P),node)+g*E[i]+
      (i===4?t40*E[0]:0)+(i===5?t50*E[0]+t54*E[4]:0)));
   return [mod(2*U[1]-O[1]),U[5],U[4],mod(2*U[0]-O[0]),O[3],O[2],O[1],O[0]];
 });
 const T=Lmat.map((row,i)=>row.map((_,j)=>mod(div(w[j],w[i])*Lmat[j][i])));
 const D=matrix(4,v=>{
   const P=pf(v), X=site.map(j=>value(P,x[j]));
   return minus(site.map(j=>value(J(P),x[j])),apply(T,X));
 });
 const A12=[...G.map(row=>[...row,...Array(8).fill(0)]),...T.map((row,i)=>[...D[i],...row])];
 const b12=[0,0,0,0,...w], keep=[0,1,2,3,5,6,7,8,9,10,11];
 if(A12[4].some((v,i)=>mod(v-(i===4?g:0)-A12[2][i]+(i===2?g:0))))throw Error("twin mismatch");
 const A=keep.map(i=>keep.map(j=>mod(A12[i][j]+(j===2?A12[i][4]:0))));
 const b=keep.map(j=>mod(b12[j]+(j===2?b12[4]:0)));
 if(A.some((row,i)=>row[i]!==g||row.slice(i+1).some(Boolean)))throw Error("shape mismatch");
 return {A,b,g,d};
}
function verify(p,{A,b},order=8){
 const {mod,dot,apply}=arithmetic(p);
 const one=b.map(()=>1), forest=Array.from({length:order},()=>[]);
 forest[0].push({v:one,weight:1}); let checks=0;
 for(let n=1;n<=order;n++){
   const branches=forest[n-1].map(({v,weight})=>{
     const den=mod(n*weight);
     if(mod(den*dot(b,v))!==1)throw Error("failed order "+n);
     return {v:apply(A,v),den};
   });
   checks+=branches.length;
   for(const {v,den} of branches) for(let k=n;k<order;k++) {
      for(const f of forest[k-n])forest[k].push({v:f.v.map((x,j)=>mod(x*v[j])),weight:mod(f.weight*den)});
   }
 }
 let v=one, fac=1;
 for(let j=2;j<=order+1;j++){v=apply(A,v);fac=mod(fac*j);}
 return {checks,chainDefect:mod(fac*dot(b,v)-1)};
}
function scan(p){
 const {mod}=arithmetic(p), result=[];
 for(let s=0;s<p;s++)if(mod(s**3-9*s*s+18*s-6)===0){
   for(let t=0;t<p;t++)if(mod(t*t-(s+3)*t+s)===0){
     let b0,b1;try{({b0,b1}=rootGates(p,s,t,0));}catch{continue;}
     for(let c=0;c<p;c++)if(mod(c*c+b1*c+b0)===0){
       try{
          const rk=tableau(p,s,t,c), tests=verify(p,rk);
          if(tests.chainDefect)result.push({p,s,t,c,gamma:rk.g,d:rk.d,...tests});
       }catch{}
     }
   }
 }
 return result;
}
module.exports={arithmetic,rootGates,tableau,verify};
