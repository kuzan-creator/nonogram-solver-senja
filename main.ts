// Nonogram solver — golfed hybrid: BP (weighted-DP marginals) + exact line
// propagation + probing + placement-branch DFS. Own code, written dense.
// Nonogram solver: loopy belief propagation (exact-DP line marginals) + batch
// decimation + probing + placement-branch DFS. Deterministic work budget,
// so two runs on the same set write byte-identical solutions.
import{readdirSync as A,readFileSync as B,mkdirSync as C,writeFileSync as D}from"node:fs";
const U=0,V=1,X=2,K=80,J=40;
let a=new Int32Array(K+1),b=new Int32Array(K+1),c=new Uint8Array((J+1)*(K+1)),d=new Uint8Array((J+1)*(K+2)),e=new Int32Array(K+1),f=new Uint8Array(K),g=new Int8Array(K),h=new Int8Array(K),i=new Uint8Array(K),j=new Uint8Array(K),ca=new Float64Array(K+1),cb=new Float64Array(K+1),m=new Float64Array((J+1)*(K+1)),n=new Float64Array((J+1)*(K+2)),o=new Float64Array(K+1),p=new Float64Array(K+1),q=new Float64Array(K),sn=new Int32Array(K*K),s=0,W=2e6;
let G=0;
// line solver: forced cells into y; false on contradiction
function L(t,u,y){
let L=t.length,k=u.length,P=L+1,Q=L+2;
a[0]=0;b[0]=0;
for(let z=0;z<L;z++){a[z+1]=a[z]+(t[z]===V?1:0);b[z+1]=b[z]+(t[z]===X?1:0)}
for(let z=0;z<=L;z++)c[z]=a[z]===0?1:0;
for(let z=1;z<=k;z++)c[z*P]=0;
for(let z=1;z<=k;z++){
let n=u[z-1],A=z*P,B=(z-1)*P;
for(let w=1;w<=L;w++){
let v=0;
if(t[w-1]!==V&&c[A+w-1])v=1;
else{let s=w-n;
if(s>=0&&b[w]-b[s]===0){
if(z===1)v=c[s];
else if(s>=1&&t[s-1]!==V&&c[B+s-1])v=1;
}}
c[A+w]=v;
}}
if(!c[k*P+L])return!1;
for(let z=0;z<=L;z++)d[k*Q+z]=a[L]-a[z]===0?1:0;
for(let z=0;z<k;z++)d[z*Q+L]=0;
for(let z=k-1;z>=0;z--){
let n=u[z],A=z*Q,B=(z+1)*Q;
for(let w=L-1;w>=0;w--){
let v=0;
if(t[w]!==V&&d[A+w+1])v=1;
else{let s=w+n;
if(s<=L&&b[s]-b[w]===0){
if(z===k-1)v=d[k*Q+s];
else if(s<L&&t[s]!==V&&d[B+s+1])v=1;
}}
d[A+w]=v;
}}
for(let z=0;z<L;z++){
let v=0;
if(t[z]!==V)for(let w=0;w<=k;w++)if(c[w*P+z]&&d[w*Q+z+1]){v=1;break}
f[z]=v;
}
for(let z=0;z<=L;z++)e[z]=0;
for(let z=0;z<k;z++){
let n=u[z];
for(let s=0;s+n<=L;s++){
if(b[s+n]-b[s]!==0)continue;
let A;
if(z===0)A=c[s];
else A=s>=1&&t[s-1]!==V&&c[z*P+s-1]?1:0;
if(!A)continue;
let w=s+n,B;
if(z===k-1)B=d[k*Q+w];
else B=w<L&&t[w]!==V&&d[(z+1)*Q+w+1]?1:0;
if(!B)continue;
e[s]++;e[w]--;
}}
let v=0;
for(let z=0;z<L;z++){
v+=e[z];
let A=v>0,B=f[z]===1;
if(!A&&!B)return!1;
y[z]=A&&B?U:A?V:X;
}
return!0;
}
function P(t,u,v,w,l=W,c2){
let{width:W2,height:H,rows:R,cols:C}=t;
let A=v??i.fill(1,0,H),B=w??j.fill(1,0,W2);
for(let x=!0;x;){
x=!1;
for(let y=0;y<H;y++){
if(!A[y])continue;
A[y]=0;
let z=0;
for(let _=0;_<W2;_++){g[_]=u[y*W2+_];if(g[_]===U)z++}
if(!z)continue;
if(++G>l)return"s";
if(!L(g.subarray(0,W2),R[y],h))return"c";
for(let _=0;_<W2;_++)if(h[_]!==g[_]){u[y*W2+_]=h[_];B[_]=1;x=!0;if(c2)c2.push(y*W2+_)}
}
for(let y=0;y<W2;y++){
if(!B[y])continue;
B[y]=0;
let z=0;
for(let _=0;_<H;_++){g[_]=u[_*W2+y];if(g[_]===U)z++}
if(!z)continue;
if(++G>l)return"s";
if(!L(g.subarray(0,H),C[y],h))return"c";
for(let _=0;_<H;_++)if(h[_]!==g[_]){u[_*W2+y]=h[_];A[_]=1;x=!0;if(c2)c2.push(_*W2+y)}
}}
for(let z=0;z<u.length;z++)if(u[z]===U)return"s";
return Q(t,u)?"o":"c";
}
function Q(t,u){
let{width:W2,height:H,rows:R,cols:C}=t;
for(let y=0;y<H;y++){for(let x=0;x<W2;x++)g[x]=u[y*W2+x];if(!L(g.subarray(0,W2),R[y],h))return!1}
for(let y=0;y<W2;y++){for(let x=0;x<H;x++)g[x]=u[x*W2+y];if(!L(g.subarray(0,H),C[y],h))return!1}
return!0;
}
function M(t,u,y){
let L=t.length,k=u.length,P=L+1,Q=L+2;
o[0]=1;p[0]=1;
for(let z=0;z<L;z++){o[z+1]=o[z]*t[z];p[z+1]=p[z]*(1-t[z])}
for(let z=0;z<=L;z++)m[z]=p[z];
for(let z=1;z<=k;z++)m[z*P]=0;
for(let z=1;z<=k;z++){
let n=u[z-1],A=z*P,B=(z-1)*P;
for(let w=1;w<=L;w++){
let v=m[A+w-1]*(1-t[w-1]),s=w-n;
if(s>=0){
let _=o[w]/o[s];
if(z===1)v+=m[s]*_;
else if(s>=1)v+=m[B+s-1]*(1-t[s-1])*_;
}
m[A+w]=v;
}}
let T=m[k*P+L];
if(!(T>1e-300))return!1;
for(let z=0;z<=L;z++)n[k*Q+z]=p[L]/p[z];
for(let z=0;z<k;z++)n[z*Q+L]=0;
for(let z=k-1;z>=0;z--){
let _=u[z],A=z*Q,B=(z+1)*Q;
for(let w=L-1;w>=0;w--){
let v=n[A+w+1]*(1-t[w]),s=w+_;
if(s<=L){
let $=o[s]/o[w];
if(z===k-1)v+=n[k*Q+s]*$;
else if(s<L)v+=n[B+s+1]*(1-t[s])*$;
}
n[A+w]=v;
}}
for(let z=0;z<L;z++)q[z]=0;
for(let z=0;z<k;z++){
let _=u[z];
for(let s=0;s+_<=L;s++){
let $=o[s+_]/o[s],A;
if(z===0)A=m[s];
else A=s>=1?m[z*P+s-1]*(1-t[s-1]):0;
if(!A)continue;
let w=s+_,B;
if(z===k-1)B=n[k*Q+w];
else B=w<L?n[(z+1)*Q+w+1]*(1-t[w]):0;
if(!B)continue;
let v=A*$*B;
for(let x=s;x<w;x++)q[x]+=v;
}}
for(let z=0;z<L;z++){
let A=q[z]/t[z],B=(T-q[z])/(1-t[z]);
y[z]=A/(A+B);
}
return!0;
}
const E2=1e-4,Q2=v=>v<E2?E2:v>1-E2?1-E2:v;
function O(t,u,R,C,A2=0.99){
let{width:W2,height:H,rows:R2,cols:C2}=t;
let w=new Float64Array(Math.max(W2,H)),y2=new Float64Array(Math.max(W2,H)),T=W2*H;
let B2=()=>{
for(let z=0;z<40;z++){
let d2=0;
for(let y=0;y<H;y++){
for(let x=0;x<W2;x++)w[x]=u[y*W2+x]===V?1-E2:u[y*W2+x]===X?E2:Q2(C[y*W2+x]);
if(!M(w.subarray(0,W2),R2[y],y2))return!1;
G+=3;
for(let x=0;x<W2;x++){let v=0.5*R[y*W2+x]+0.5*y2[x];d2=Math.max(d2,Math.abs(v-R[y*W2+x]));R[y*W2+x]=v}
}
for(let x=0;x<W2;x++){
for(let y=0;y<H;y++)w[y]=u[y*W2+x]===V?1-E2:u[y*W2+x]===X?E2:Q2(R[y*W2+x]);
if(!M(w.subarray(0,H),C2[x],y2))return!1;
G+=3;
for(let y=0;y<H;y++){let v=0.5*C[y*W2+x]+0.5*y2[y];d2=Math.max(d2,Math.abs(v-C[y*W2+x]));C[y*W2+x]=v}
}
if(d2<1e-3||G>W)break;
}
return!0;
};
for(let z=0;z<200;z++){
if(G>W)return"s";
if(!B2())return"c";
let v=P(t,u);
if(v==="o")return"o";
if(v==="c")return"c";
let _=0,n2=0;
for(let x=0;x<T;x++){
if(u[x]!==U)continue;
n2++;
if((R[x]>A2&&C[x]>A2)||(R[x]<1-A2&&C[x]<1-A2)){u[x]=R[x]>0.5?V:X;R[x]=C[x]=R[x]>0.5?1-E2:E2;_++}
}
if(n2===0)return P(t,u);
if(_===0)return"s";
}
return"s";
}
function N(t,u,v){
let{width:W2,height:H}=t;
let A=new Int32Array(H),B=new Int32Array(W2);
for(let y=0;y<H;y++)for(let x=0;x<W2;x++)if(u[y*W2+x]===U){A[y]++;B[x]++}
let y=[];
for(let _=0;_<H;_++)if(A[_]>0&&A[_]<=v)for(let x=0;x<W2;x++)if(u[_*W2+x]===U)y.push(_*W2+x);
if(v<1000)for(let _=0;_<W2;_++)if(B[_]>0&&B[_]<=v)for(let y2=0;y2<H;y2++)if(u[y2*W2+_]===U)y.push(y2*W2+_);
if(y.length)return y;
let a2=-1,b2=1/0,c2=!0;
for(let _=0;_<H;_++)if(A[_]>0&&A[_]<b2){b2=A[_];a2=_;c2=!0}
for(let _=0;_<W2;_++)if(B[_]>0&&B[_]<b2){b2=B[_];a2=_;c2=!1}
if(a2<0)return y;
if(c2){for(let x=0;x<W2;x++)if(u[a2*W2+x]===U)y.push(a2*W2+x)}
else{for(let _=0;_<H;_++)if(u[_*W2+a2]===U)y.push(_*W2+a2)}
return y;
}
function Z(t,u,v=1/0){
let w0=G;
let lim=Math.min(W,w0+v);
let w=P(t,u,null,null,lim);
if(w!=="s"||G>W)return w;
let{width:W2,height:H}=t;
for(let _=!0;_;){
_=!1;
for(let $ of N(t,u,1000)){
if(u[$]!==U)continue;
let A=[];
for(let z of[V,X]){
let x=u.slice();x[$]=z;
let y=[];
let dr=new Uint8Array(H),dc=new Uint8Array(W2);dr[($/W2)|0]=1;dc[$%W2]=1;
let r=P(t,x,dr,dc,lim,y);
A.push({s:r,g:x,c:y});
if(r==="o"){u.set(x);return"o"}
if(G-w0>v)return"s";
}
let[B2,C2]=A;
if(B2.s==="c"&&C2.s==="c")return"c";
let n2=!1;
if(B2.s==="c"){u.set(C2.g);n2=!0}
else if(C2.s==="c"){u.set(B2.g);n2=!0}
else{
s++;
let d2=B2.c;
for(let x of C2.c)d2.push(x);
for(let x of d2){
if(sn[x]===s)continue;
sn[x]=s;
if(u[x]===U&&B2.g[x]!==U&&B2.g[x]===C2.g[x]){u[x]=B2.g[x];n2=!0}
}
if(n2){
let x=P(t,u,null,null,lim);
if(x!=="s")return x;
if(G-w0>v)return"s";
}}
if(n2)_=!0;
}}
return"s";
}
function Y(t,u){
let L=t.length,k=u.length;
let A=ca,B=cb;
a[0]=0;b[0]=0;
for(let z=0;z<L;z++){a[z+1]=a[z]+(t[z]===V?1:0);b[z+1]=b[z]+(t[z]===X?1:0)}
for(let z=0;z<=L;z++)A[z]=a[z]===0?1:0;
for(let z=1;z<=k;z++){
let n=u[z-1];
B.fill(0);
for(let w=1;w<=L;w++){
let v=0;
if(t[w-1]!==V)v+=B[w-1];
let s=w-n;
if(s>=0&&b[w]-b[s]===0){
if(z===1)v+=A[s];
else if(s>=1&&t[s-1]!==V)v+=A[s-1];
}
B[w]=Math.min(49,v);
}
for(let z2=0;z2<=L;z2++){let v=A[z2];A[z2]=B[z2];B[z2]=v}
}
return A[L];
}
function $(t,u){
let L=t.length,k=u.length;
let y=[],A=new Int8Array(L);
let R=(v,w)=>{
if(y.length>=49)return;
if(v===k){
for(let z=w;z<L;z++)if(t[z]===V)return;
for(let z=0;z<L;z++)if(A[z]===0)A[z]=X;
y.push(A.slice());
return;
}
let n=u[v];
for(let s=w;s+n<=L;s++){
let z=!0;
for(let x=s;x<s+n;x++)if(t[x]===X){z=!1;break}
if(!z)continue;
if(s>0&&t[s-1]===V)continue;
if(s+n<L&&t[s+n]===V)continue;
let B=!1;
for(let x=w;x<s;x++)if(t[x]===V){B=!0;break}
if(B)break;
let C=A.slice();
for(let x=w;x<s;x++)A[x]=X;
for(let x=s;x<s+n;x++)A[x]=V;
if(s+n<L)A[s+n]=X;
R(v+1,s+n+1);
A.set(C);
if(t[s]===V)break;
}};
R(0,0);
return y;
}
function D2(t,u,v2=0){
if(G>W)return null;
let w=Z(t,u,v2===0?1/0:6000);
if(w==="o")return u;
if(w==="c")return null;
let{width:W2,height:H,rows:R,cols:C}=t;
let A=null;
let B=(x,y,z,_2)=>{
let n2=0;
for(let _=0;_<x.length;_++)if(x[_]===U)n2++;
if(!n2)return;
let c2=Y(x,y,48);
if(c2>1&&c2<=48&&(!A||c2<A.c))A={r:z,i:_2,c:c2};
};
for(let y=0;y<H;y++){
for(let x=0;x<W2;x++)g[x]=u[y*W2+x];
B(g.subarray(0,W2),R[y],!0,y);
if(A&&A.c===2)break;
}
if(!A||A.c>2)for(let x=0;x<W2;x++){
for(let y=0;y<H;y++)g[y]=u[y*W2+x];
B(g.subarray(0,H),C[x],!1,x);
if(A&&A.c===2)break;
}
if(A){
let x=A.r?Array.from({length:W2},(_,y)=>u[A.i*W2+y]):Array.from({length:H},(_,y)=>u[y*W2+A.i]);
let y=A.r?R[A.i]:C[A.i];
for(let z of $(new Int8Array(x),y,49)){
let _=u.slice();
if(A.r)for(let q=0;q<W2;q++)_[A.i*W2+q]=z[q];
else for(let q=0;q<H;q++)_[q*W2+A.i]=z[q];
let w2=D2(t,_,v2+1);
if(w2)return w2;
if(G>W)return null;
}
return null;
}
let b2=1/0,c2=-1;
for(let y=0;y<H;y++){
let n2=0,z=-1;
for(let x=0;x<W2;x++)if(u[y*W2+x]===U){n2++;if(z<0)z=y*W2+x}
if(n2&&n2<b2){b2=n2;c2=z}
}
for(let x=0;x<W2;x++){
let n2=0,z=-1;
for(let y=0;y<H;y++)if(u[y*W2+x]===U){n2++;if(z<0)z=y*W2+x}
if(n2&&n2<b2){b2=n2;c2=z}
}
if(c2<0)return null;
for(let z of[V,X]){
let _=u.slice();_[c2]=z;
let w2=D2(t,_,v2+1);
if(w2)return w2;
if(G>W)return null;
}
return null;
}
function S(t){
let{width:W2,height:H}=t;
for(let A2 of[0.99,0.999,0.9999,0.99999]){
let u=new Int8Array(W2*H),R=new Float64Array(W2*H).fill(0.5),C=new Float64Array(W2*H).fill(0.5);
let w=O(t,u,R,C,A2);
if(w==="o")return u;
if(w==="c")continue;
let v2=D2(t,u);
if(v2)return v2;
if(G>=W)break;
}
return D2(t,new Int8Array(W2*H));
}
function T(t){
let x=t.trim().split("\n"),[W2,H]=x[0].split(" ").map(Number);
let y=z=>z.trim()==="0"?[]:z.trim().split(/\s+/).map(Number);
return{width:W2,height:H,rows:x.slice(1,1+H).map(y),cols:x.slice(1+H,1+H+W2).map(y)};
}
const I=process.env.MAKEFUN_INPUT_DIR??"/input",O2=process.env.MAKEFUN_OUTPUT_DIR??"/output";
for(let id of A(I).sort()){
let t=T(B(I+"/"+id+"/puzzle.txt","utf8"));
G=0;
let u=S(t)??new Int8Array(t.width*t.height),y=[];
for(let z=0;z<t.height;z++){
let w="";
for(let x=0;x<t.width;x++)w+=u[z*t.width+x]===V?"#":".";
y.push(w);
}
C(O2+"/"+id,{recursive:!0});
D(O2+"/"+id+"/solution.txt",y.join("\n")+"\n");
}
