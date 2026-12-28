// Counts words on q letters without tangrams of at most K cuts, by trying all cuts, all choices of a side and all orders.
// No code in common with merged.py. Usage: orders q K
#include <bits/stdc++.h>
using namespace std; int K; unordered_map<string,bool> memo;
bool tang(const string&w){ auto it=memo.find(w); if(it!=memo.end())return it->second; int n=w.size(),h=n/2; bool r=false;
 for(int p=2;p<=min(n,K+1)&&!r;p++){ vector<int>c(p+1); c[0]=0;c[p]=n; for(int i=1;i<p;i++)c[i]=i;
  while(!r){ for(int m=1;m<(1<<p)&&!r;m+=2){ int l=0; for(int i=0;i<p;i++)if(m>>i&1)l+=c[i+1]-c[i]; if(l!=h)continue;
    int cnt[4]={0}; vector<int>U,V; for(int i=0;i<p;i++){bool b=m>>i&1;(b?U:V).push_back(i); for(int j=c[i];j<c[i+1];j++)cnt[w[j]-'0']+=b?1:-1;}
    if(cnt[0]||cnt[1]||cnt[2]||cnt[3])continue;
    set<string>S; sort(U.begin(),U.end()); do{string s;for(int i:U)s+=w.substr(c[i],c[i+1]-c[i]);S.insert(s);}while(next_permutation(U.begin(),U.end()));
    do{string s;for(int i:V)s+=w.substr(c[i],c[i+1]-c[i]); if(S.count(s)){r=true;break;}}while(next_permutation(V.begin(),V.end())); }
   int i=p-1; while(i>0&&c[i]==n-p+i)i--; if(!i)break; c[i]++; for(int j=i+1;j<p;j++)c[j]=c[j-1]+1; } }
 return memo[w]=r; }
int main(int a,char**v){int q=atoi(v[1]);K=atoi(v[2]);vector<string>L{""};for(int n=1;n<40&&L.size();n++){vector<string>N;for(auto&u:L){int m=u.empty()?0:*max_element(u.begin(),u.end())-'0'+1;for(int x=0;x<min(q,m+1);x++){string s=u+char('0'+x);int par=0;bool ok=true;for(int j=n-1;j>=0&&ok;j--){par^=1<<(s[j]-'0');if(!par){string t=s.substr(j);map<char,char>r;for(char&ch:t){if(!r.count(ch)){char z='0'+r.size();r[ch]=z;}ch=r[ch];}ok=!tang(t);}}if(ok)N.push_back(s);}}L=N;printf("%d:%zu ",n,L.size());fflush(stdout);}puts("");}
