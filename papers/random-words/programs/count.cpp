// Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
// Theorem 3.2 of Section 3 of "What does a random word or permutation contain?": A(n) modulo primes P = 1 mod (n+1).
// usage: count n primes [skip]. Prints n, P, A(n) mod P. The program values.py combines the residues.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
u64 P; inline u64 mul(u64 a,u64 b){return (u128)a*b%P;} inline u64 add(u64 a,u64 b){a+=b; return a>=P?a-P:a;} inline u64 sub(u64 a,u64 b){return a>=b?a-b:a+P-b;}
u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=mul(a,a)) if(e&1) r=mul(r,a); return r;}
bool isprime(u64 n){ if(n<2||n%2==0) return n==2; u64 d=n-1;int s=0; while(d%2==0){d/=2;s++;} u64 save=P;P=n;bool ok=true;
 for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){ if(n%a==0){ok=n==a;break;} u64 x=pw(a,d); if(x==1||x==n-1) continue; bool c=false; for(int i=1;i<s&&!c;i++){x=mul(x,x); if(x==n-1)c=true;} if(!c){ok=false;break;} } P=save; return ok;}
int n; u64 w[64],fac[64],inv[64],ifac[64]; int c[64]; u64 total; 
// group variables with equal value: distinct exponents e_1..e_r with multiplicities m
u64 eval(){
  int r=0; static int ex[32],m[32]; for(int i=0;i<=n;i++) if(c[i]){ex[r]=i;m[r]=c[i];r++;}
  int N=n+1; static u64 E[40],Ej[32][40]; memset(E,0,sizeof E);E[0]=1; int d=0;
  for(int a=0;a<r;a++) for(int q=0;q<m[a];q++){ u64 y=w[(N-ex[a])%N]; d++; for(int k=d;k>=1;k--) E[k]=add(E[k],mul(y,E[k-1])); }
  static u64 R[32],B[32][32],M[32][64];
  for(int a=0;a<r;a++){ u64 y=w[(N-ex[a])%N]; Ej[a][0]=1; for(int k=1;k<n;k++) Ej[a][k]=sub(E[k],mul(y,Ej[a][k-1])); }
  static u64 px[40];
  u64 s1=0; for(int a=0;a<r;a++) s1=add(s1,mul(m[a],w[(N-ex[a])%N]));
  for(int a=0;a<r;a++){ for(int k=0;k<=n;k++) px[k]=mul(fac[k],w[ex[a]*k%N]);
    u64 t=0; for(int k=0;k<=n;k++) t=add(t,mul(px[k],E[k])); R[a]=t;
    for(int b=0;b<r;b++){ u64 v=0; for(int k=0;k<n;k++) v=add(v,mul(px[k],Ej[b][k])); B[a][b]=mul(v,w[(ex[a]-ex[b]+N)%N]); } }
  // full matrix is diag(R) - B blown up with multiplicities.  det of principal submatrix with multiplicities m': prod R_a^{m'_a} det(I - diag(m'_b) ... )
  // = prod R_a^{m'_a - 1} det( R_a [a=b] - B_ab m'_b ) for m'_a >= 1.   Do it for every t (class a loses one).
  u64 res=0;
  for(int t=0;t<r;t++){
    static int id[32]; int q=0; u64 f=1; 
    for(int a=0;a<r;a++){ int mm=m[a]-(a==t); if(mm>0){ id[q++]=a; for(int z=1;z<mm;z++) f=mul(f,R[a]); } }
    for(int i=0;i<q;i++) for(int j=0;j<q;j++){ int a=id[i],b=id[j]; int mm=m[b]-(b==t); M[i][j]=sub(i==j?R[a]:0,mul(B[a][b],mm)); }
    u64 det=1; for(int i=0;i<q;i++){ int p=i; while(p<q&&!M[p][i])p++; if(p==q){det=0;break;} if(p!=i){for(int j=i;j<q;j++)swap(M[p][j],M[i][j]);det=sub(0,det);} det=mul(det,M[i][i]); u64 iv=pw(M[i][i],P-2);
      for(int k=i+1;k<q;k++) if(M[k][i]){u64 g=mul(M[k][i],iv); for(int j=i;j<q;j++) M[k][j]=sub(M[k][j],mul(g,M[i][j]));} }
    res=add(res,mul(mul(m[t],w[ex[t]]),mul(R[t],mul(f,det))));
  }
  return mul(res,s1);
}
void rec(int i,int sum,u64 wt){ // partial sums c_0..c_i >= i+1 for i<n, total n
  if(i==n){ c[n]=n-sum; if(c[n]!=0) {} total=add(total,mul(mul(wt,ifac[c[n]]),eval())); return; }
  for(int v=max(0,i+1-sum); sum+v<=n; v++){ c[i]=v; rec(i+1,sum+v,mul(wt,ifac[v])); }
}
int main(int ac,char**av){ n=atoi(av[1]); int np=atoi(av[2]); int first=ac>3?atoi(av[3]):0; u64 q=((1ull<<61)/(n+1))*(n+1)+1; int got=0;
  for(;got<first+np;q-=n+1){ if(!isprime(q)) continue; got++; if(got<=first) continue; P=q; u64 g=2; u64 o; while(true){ o=pw(g,(P-1)/(n+1)); bool ok=true; for(int d=1;d<=n;d++) if(pw(o,d)==1) ok=false; if(ok) break; g++; }
    w[0]=1; for(int i=1;i<=n;i++) w[i]=mul(w[i-1],o); fac[0]=ifac[0]=1; for(int i=1;i<=n+1;i++){fac[i]=mul(fac[i-1],i); ifac[i]=pw(fac[i],P-2);} total=0; rec(0,0,1);
    u64 res=mul(mul(total,fac[n]),pw(pw(n+1,P-2),n-1)); printf("%d %llu %llu\n",n,P,add(res,1)); fflush(stdout); } }
