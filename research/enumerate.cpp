// Direct enumeration: each child profile exactly once. No DP or solver dependency.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U=std::uint64_t;
U choose(int n,int k) {
  if(k<0||k>n) return 0;
  U a=1;
  for(int i=1;i<=std::min(k,n-k);++i) a=a*(n+1-i)/i;
  return a;
}
int w(int s){return s<=2?11:s==3?12:14;}
int omega(int s){return (s-1)*w(s);}
struct Census {
  int n,j; U count=0,largest=0; std::vector<int> at;
  std::vector<int> blocks;
  void partition(int remaining,int parts,int least) {
    if(parts==0){
      if(remaining)return;
      auto a=blocks;
      int T=0;for(int b:a)T+=omega(b);
      std::array<std::array<U,16>,16> cost{};
      for(auto x:a)for(auto y:a)if(x+y<=n-j+1){
        int s=x+y; U den=choose(s,x)*(T-omega(x)-omega(y)+omega(s));
        cost[x][y]=(1000000ULL*w(s)+den-1)/den;
      }
      do{
        U load=0;
        for(int i=0;i<j;++i)load+=cost[a[i]][a[i+1]];
        if(load>largest){largest=load;at=a;}
        ++count;
      }while(std::next_permutation(a.begin(),a.end()));
      return;
    }
    for(int s=least;s*parts<=remaining;s++){
      blocks.push_back(s);partition(remaining-s,parts-1,s);blocks.pop_back();
    }
  }
  void verify(U expected) {
    partition(n,j+1,1);
    if(count!=choose(n-1,j)||largest!=expected) std::exit(1);
    std::cout<<"n="<<n<<" j="<<j<<" profiles="<<count<<" max="<<largest<<" at:";
    for(int x:at)std::cout<<" "<<x;
    std::cout<<"\n";
  }
};
int main(){
  Census{20,14}.verify(987742);
  Census{31,22}.verify(1009194); // negative control: THIS sufficient rule fails
  Census{33,23}.verify(933833);
}
