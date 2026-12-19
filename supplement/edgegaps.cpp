// Moving left edge of Rule 30. Check even gaps 4 through 66.
// Trevor Cappallo and OpenAI Codex, December 2026.
// Each pair of paths must have complementary labels at every step.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
using V=vector<U>;
constexpr U even=0x5555555555555555ULL;
U spread(U v){return 3*_pdep_u64(v,even);}
U collapse(U v){return _pext_u64(v|(v>>1),even);}
pair<int,int> back(U x,int m){
 U a=0,b=x;
 for(int j=0;j<m;j++){
  a=(a>>1)^(a|b);
  b=(b>>1)^(b|a);
 }
 return {int(a&1),int(b&1)};
}
// One bit for each m-bit word, testing E_m = 1. O_m is stored for words with last bit 0.
pair<V,V> init(){
 V e(2),o(2);
 for(int i=0;i<128;i++){
  auto [a,b]=back(i,7);
  e[i/64]|=U(a)<<(i%64);o[i/64]|=U(b)<<(i%64);
 }
 return {e,o};
}
pair<V,V> advance_table(const V&e,const V&o){
 size_t L=e.size();
 V f(2*L),p(2*L);
 for(U j=0;j<2*L;j++){
  U x=e[j%L],y=o[j%L]^(j>=L?~0ULL:0);
  f[j]=spread(e[j/2]>>(32*(j%2)))^(x|y);
  p[j]=spread(o[j/2]>>(32*(j%2)))^(f[j]|y);
 }
 return {move(f),move(p)};
}
bool has(const V&a,U j){return (a[j/64]>>(j%64))&1;}
void removeBit(V&a,U j){a[j/64]&=~(1ULL<<(j%64));}
template<typename F> void forbits(const V&a,F run){
 for(U j=0;j<a.size();j++)for(U x=a[j];x;x&=x-1)run(j*64+__builtin_ctzll(x));
}
// Graph on words with the usual suffix-prefix overlaps. Delete vertices missing a successor or a predecessor.
vector<U> trim(V a){
 U H=a.size()/2,N=64*H;
 {V b(2*H);
 for(int r=0;r<253;r++){
  U cnt=0;
  for(U j=0;j<H;j++){
   U p=collapse(a[2*j])|(collapse(a[2*j+1])<<32);
   for(U i:{j,j+H}){
    U z=spread((a[i/2]|a[i/2+H])>>(32*(i%2)));
    U x=b[i]=a[i]&p&z;
    cnt+=__builtin_popcountll(x);
   }
  }
  swap(a,b);
  if(cnt<max<U>(6000,2*N/100))break;
 }}
 auto bad=[&](U i){
  U v=2*i%(2*N);
  return (!has(a,i/2)&&!has(a,i/2+N))||(!has(a,v)&&!has(a,v+1));};
 // Scan every surviving word, propagate deletions immediately in a local queue. No pass limit here.
 vector<U> q;
 auto visit=[&](U i){if(has(a,i)&&bad(i)){q.push_back(i);removeBit(a,i);}};
 forbits(a,[&](U k){
  visit(k);
  while(!q.empty()){
   U i=q.back();q.pop_back();U j=2*i%(2*N);
   visit(i/2);visit(i/2+N);visit(j);visit(j+1);
  }
 });
 vector<U> v;
 forbits(a,[&](U i){assert(!bad(i));v.push_back(i);});
 return v;
}
int main(int argc,char**argv){
#ifdef NDEBUG
#error assertions required
#endif
 const int last=argc>1?atoi(argv[1]):32;
 assert(1<=last&&last<=32);
 auto [e,o]=init();
 for(int m=1;m<=last;m++){
  if(m>7)tie(e,o)=advance_table(e,o);
  vector<U> v;
  // Direct enumeration at small widths. No packed table needed.
  if(m<7){
   for(U w=0;w<(1ULL<<m);w++) if(back(w,m).first) v.push_back(w);
  }else v=trim(e);
  int n=v.size();
  cout<<"gap "<<2*m+2<<" vertices "<<n<<flush;
  assert(n<20000);
  // Label each edge by O_m. At most one edge for each prescribed output.
  vector<array<int,2>> g(n,{-1,-1});
  for(int i=0;i<n;i++){
   U w=v[i];
   auto d=back(w,m);
   assert(d.first==1&&(m<7||d.second==has(o,w)));
   for(int b=0;b<=1;b++){
    U y=(w+(U(b)<<m))>>1;
    int j=lower_bound(v.begin(),v.end(),y)-v.begin();
    if(j==n||v[j]!=y)continue;
    int u=back(w+(U(b)<<m),m).second;
    assert(u==(d.second^b));
    g[i][u]=j;
   }
  }
  // Test all components with a cycle, including those not preserved by lane exchange.
  vector<int> color(size_t(n)*n),lo(size_t(n)*n),st;
  int age=0,conflict=0,largest=0;
  function<void(int)> visit=[&](int s){
   lo[s]=color[s]=++age;st.push_back(s);
   for(int b=0;b<=1;b++){
    int i=g[s/n][b],j=g[s%n][!b];
    if(i<0||j<0)continue;
    int k=i*n+j;
    if(!color[k]){visit(k);lo[s]=min(lo[s],lo[k]);}
    else lo[s]=min(lo[s],color[k]);}
   if(lo[s]==color[s]){
    vector<int> comp;
    do{
     int u=st.back();st.pop_back();color[u]=n*n+1;

     comp.push_back(u);
     if(u==s)break;
    }while(true);
    if(comp.size()>1){
     largest=max(largest,(int)comp.size());
     sort(comp.begin(),comp.end());
     for(int x:comp){
      int deg=0;
      for(int b:{0,1}){
       int i=g[x/n][b],j=g[x%n][!b];
       if(i>=0&&j>=0&&binary_search(comp.begin(),comp.end(),i*n+j))deg++;
      }
      if(deg!=1)conflict++;
     }
    }
    else{
     int loops=0;
     for(int b:{0,1}) loops+=g[s/n][b]==s/n && g[s%n][!b]==s%n;
     assert(loops<=1);
     largest=max(largest,loops);
    }
   }
  };
  for(int s=0;s<n*n;s++)if(!color[s])visit(s);
  cout<<" max cycle "<<largest<<" failures "<<conflict<<endl;
  assert(conflict==0);
 }
}
