// Run with Node.js. All asserted bounds use outward-rounded BigInt intervals.
// The decimal output is for orientation. See README.md for the proof.

const W=[[2n],[0n,-2n]];
for(let n=2;n<=6;n++){const w=Array(n+1).fill(0n); for(let j=0;j<W[n-1].length;j++) w[j+1]-=2n*W[n-1][j]; for(let j=0;j<W[n-2].length;j++) w[j+1]-=W[n-2][j];W.push(w);}
const p=[120n,120n,60n,20n,5n,1n];
function poly(){return Array.from({length:13},()=>Array(7).fill(0n));}
const F=poly(),D=poly(),M=poly();
F[0][0]=-14400n;
for(let i=0;i<6;i++){F[2*i][i]+=p[i]*p[i];for(let j=0;j<i;j++)W[i-j].forEach((w,k)=>{F[i+j][j+k]+=p[i]*p[j]*w;});W[6-i].forEach((w,k)=>{if(w)D[i][i+k-3]+=p[i]*w;});}
for(let i=0;i<13;i++)for(let j=0;j<7;j++)M[i][j]=4n*F[i][j];
for(let i=0;i<6;i++)for(let j=0;j<6;j++)for(let k=0;k<4;k++)for(let l=0;l<4;l++)M[i+j][k+l]-=D[i][k]*D[j][l];
function deriv(A,axis){const B=poly();for(let i=0;i<13;i++)for(let j=0;j<7;j++){const n=axis?j:i;if(n)B[i-(axis?0:1)][j-(axis?1:0)]=BigInt(n)*A[i][j];}return B;}
const X=deriv(M,0),T=deriv(M,1),TX=deriv(T,0),TT=deriv(T,1);

const scale=10n**30n;
function floor(n,d){return n/d-(n<0n && n%d!==0n?1n:0n);}
function ceil(n,d){return -floor(-n,d);}
function rat(n,d=1n){if(d<=0n)throw Error("negative denominator");return [floor(n*scale,d),ceil(n*scale,d)];}
const Z=rat(0n),O=rat(1n);
function add(a,b){return [a[0]+b[0],a[1]+b[1]];}
function neg(a){return [-a[1],-a[0]];}
function sub(a,b){return add(a,neg(b));}
function mul(a,b){const q=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].sort((a,b)=>a<b?-1:a>b?1:0);return [floor(q[0],scale),ceil(q[3],scale)];}
function div(a,b){if(b[0]<=0n)throw Error("divide by possibly nonpositive");return mul(a,[floor(scale*scale,b[1]),ceil(scale*scale,b[0])]);}
function pow(a,n){let b=O;for(let i=0;i<n;i++)b=mul(a,b);return b;}
function dec(s){const [a,b=""]=s.split(".");return rat(BigInt(a+b),10n**BigInt(b.length));}
function box(a,b){return [dec(a)[0],dec(b)[1]];}
function around(a,r){return [a[0]-r[1],a[1]+r[1]];}
function abs(a){return a[1]>-a[0]?a[1]:-a[0];}
function show(a){return a.map(x=>Number(x)/Number(scale));}
function check(b,msg){if(!b)throw Error(msg);}
function bin(n,k){return k===0?1n:k>n?0n:bin(n-1,k)+bin(n-1,k-1);}
function bern(a){return a.map((_,i)=>a.slice(0,i+1).reduce((s,c,j)=>add(s,mul(c,rat(bin(i,j),bin(a.length-1,j)))),Z));}
function evalCoeffs(a,x){return a.reduceRight((v,c)=>add(mul(v,x),c),Z);}
function ev(A,x,t){return evalCoeffs(A.map(c=>evalCoeffs(c.map(v=>rat(v)),t)),x);}

const center=[dec("4.753242838599"),dec("0.844493830452")], radius=dec("0.0000000001");
const [x,t]=center.map(v=>around(v,radius));
const C=[[dec("0.000006768609906"),Z],[dec("0.000000095148842"),dec("-0.000000332362775")]];
const jac=[[ev(X,x,t),ev(T,x,t)],[ev(TX,x,t),ev(TT,x,t)]], value=[ev(M,...center),ev(T,...center)];
const disp=C.map(row=>row.reduce((s,c,i)=>add(s,mul(c,value[i])),Z));
const norm=C.map((row,i)=>[0,1].reduce((s,j)=>s+abs(row.reduce((v,c,k)=>sub(v,mul(c,jac[k][j])),i===j?O:Z)),0n));
check(disp.every(a=>abs(a)<dec("0.000000000001")[0]),"fixed point displacement");
check(norm.every(a=>a<dec("0.000033")[0]),"fixed point contraction");
const k=div(neg(ev(D,x,t)),mul(rat(2n),mul(pow(x,6),pow(t,3))));
const q=Array.from({length:7},(_,j)=>evalCoeffs(F.map(c=>rat(c[j])),x));
for(let j=0;j<4;j++)q[j+3]=add(q[j+3],mul(mul(k,pow(x,6)),evalCoeffs(D.map(c=>rat(c[j])),x)));
q[6]=add(q[6],pow(mul(k,pow(x,6)),2));
const g=[];
for(let i=6;i>=3;i--)g[i-3]=sub(add(q[i],mul(mul(rat(2n),t),g[i-2]??Z)),mul(pow(t,2),g[i-1]??Z));
const circleBern=bern(g);
check(circleBern.every(a=>a[1]<0n),"tangent quotient Bernstein signs");
const tangentAlpha=div(k,rat(120n));

const r=box("1.491320186226","1.491320186227"),u=pow(r,2);
const imag=y=>mul(y,evalCoeffs([O,rat(-1n,6n),rat(1n,120n)],pow(y,2)));
check(imag([r[0],r[0]])[1]<scale && imag([r[1],r[1]])[0]>scale,"imaginary contact isolation");
const alpha=div(evalCoeffs([O,rat(-1n,2n),rat(1n,24n)],u),pow(u,3));
const d1=sub(alpha,rat(1n,960n)),d2=sub(rat(1n,14400n),div(alpha,rat(12n)));
check(d2[1]<0n && add(d1,mul(rat(2n),mul(u,d2)))[0]>0n,"imaginary gradient sign");

const cheb=[[1n],[0n,-1n]];
for(let i=2;i<=6;i++){
  const f=Array(i+1).fill(0n);
  cheb[i-1].forEach((v,j)=>{f[j+1]-=2n*v;});
  cheb[i-2].forEach((v,j)=>{f[j]-=v;});
  cheb.push(f);
}
const coefficients=[O,O,rat(1n,2n),rat(1n,6n),rat(1n,24n),rat(1n,120n),alpha].map((v,i)=>mul(v,pow(r,i)));
const arc=Array(7).fill(Z);arc[0]=neg(O);
for(let j=0;j<=6;j++)for(let k=0;k<=6;k++)cheb[Math.abs(j-k)].forEach((v,i)=>{arc[i]=add(arc[i],mul(rat(v),mul(coefficients[j],coefficients[k])));});
const arcBern=bern(arc.slice(1));check(arcBern.every(a=>a[1]<0n),"half-disk arc Bernstein signs");

const P=[rat(600n),rat(-240n),rat(60n),rat(-10n),O];
const m=box("5.075868476217","5.075868476219");
function realEq(x){return sub(mul(x,evalCoeffs(P,x)),rat(1440n));}
check(realEq([m[0],m[0]])[1]<0n && realEq([m[1],m[1]])[0]>0n,"negative-real contact isolation");
const U=x=>div(evalCoeffs([O,rat(-1n,2n),rat(1n,6n),rat(-1n,24n),rat(1n,120n)],x),pow(x,5));
const alphaReal=sub(U(m),div(rat(2n),pow(m,6)));
const reach=box("6.2624928003","6.2624928005");
check(U([reach[0],reach[0]])[0]>alphaReal[1] && U([reach[1],reach[1]])[1]<alphaReal[0],"negative-real reach isolation");
check(alphaReal[0]>0n && alphaReal[1]<tangentAlpha[0] && tangentAlpha[1]<rat(1n,720n)[0] && rat(1n,720n)[1]<alpha[0],"parameter ordering");
console.log(JSON.stringify({alphaReal:show(alphaReal),reach:show(reach),tangentAlpha:show(tangentAlpha),tangentRadius:show(div(x,rat(2n))),t:show(t),displacement:disp.map(show),contraction:norm.map(x=>Number(x)/Number(scale)),circleBern:circleBern.map(show),imaginaryAlpha:show(alpha),imaginaryRadius:show(r),arcBern:arcBern.map(show)},null,2));
