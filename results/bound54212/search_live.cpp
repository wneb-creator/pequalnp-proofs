// Exhaustive live-signature search on all 24 promised assignments.
// A successor replaces two live signatures by AND/OR and optionally retains
// either source, as allowed by the remaining live-cardinality bound.
// Constants need no transitions: AND/OR with a constant is a constant or copy.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <unordered_set>
#include <vector>
using U=uint32_t;
constexpr U goal=288361, full=(1u<<24)-1, bad=full^goal;
struct State { std::array<U,11> w{}; uint8_t n=0,k=0;
 bool operator==(State const&o) const { return n==o.n && k==o.k && w==o.w; }
};
struct Hash { size_t operator()(State const&s) const {
 uint64_t h=s.k*100+s.n;
 for(unsigned i=0;i<s.n;i++) { h ^= uint64_t(s.w[i])+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); }
 return h;
}};
std::unordered_set<State,Hash> dead;
std::array<uint64_t,11> bydepth{},pruned{};
uint64_t calls=0, transitions=0, memo=0;
std::chrono::steady_clock::time_point started;
std::vector<std::string> witness;
std::vector<unsigned> pos;
std::ofstream certificate;

bool separates(State const&s) {
 for(unsigned p:pos) {
  U common=full;
  for(unsigned i=0;i<s.n;i++) if(s.w[i]&(1u<<p)) common &=s.w[i];
  if(common&bad) return false;
 }
 return true;
}
bool search(State const&s) {
 ++calls;
 if(s.n==1 && s.w[0]==goal) return true;
 if(s.k==0 || s.n>s.k+1 || s.n<2) return false;
 if(dead.count(s)) { ++memo; return false; }
 ++bydepth[s.k];
 if((calls & ((1u<<20)-1))==0) {
  double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
  std::fprintf(stderr,"calls=%llu states=%zu transitions=%llu elapsed=%.3f\n",(unsigned long long)calls,dead.size(),(unsigned long long)transitions,sec);
 }
 for(unsigned i=0;i<s.n;i++) for(unsigned j=i+1;j<s.n;j++) {
  U a=s.w[i],b=s.w[j];
  for(unsigned op=0;op<2;op++) {
   U z=op ? a|b : a&b;
   if(std::binary_search(s.w.begin(),s.w.begin()+s.n,z)) continue;
   for(unsigned keep=0;keep<4;keep++) {
    State t; t.k=s.k-1;
    for(unsigned q=0;q<s.n;q++) if((q!=i && q!=j) || (q==i && (keep&1)) || (q==j && (keep&2))) t.w[t.n++]=s.w[q];
    t.w[t.n++]=z;
    if(t.n>t.k+1) continue;
    ++transitions;
    if(!separates(t)) { ++pruned[t.k]; continue; }
    std::sort(t.w.begin(),t.w.begin()+t.n);
    if(search(t)) {
     witness.push_back(std::to_string(a)+(op?" OR ":" AND ")+std::to_string(b)+" = "+std::to_string(z)+" keep="+std::to_string(keep));
     return true;
    }
   }
  }
 }
 dead.insert(s);
 return false;
}
int main(int argc,char**argv) {
 unsigned budget=argc>1?std::strtoul(argv[1],nullptr,10):10;
 if(budget>10) { std::fprintf(stderr,"This implementation supports budgets at most 10.\n"); return 2; }
 for(unsigned p=0;p<24;p++) if(goal&(1u<<p)) pos.push_back(p);
 State s; s.k=budget;
 for(unsigned v=0;v<10;v++) {
  U w=0;
  for(unsigned a=0;a<4;a++) for(unsigned b=0;b<6;b++) if(v<4 ? a==v : b==v-4) w|=1u<<(6*a+b);
  s.w[s.n++]=w;
 }
 std::sort(s.w.begin(),s.w.begin()+s.n);
 if(!separates(s)) return 3;
 started=std::chrono::steady_clock::now();
 bool found=search(s);
 double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
 std::printf("found=%d calls=%llu states=%zu memo=%llu transitions=%llu elapsed=%.6f\n",found,(unsigned long long)calls,dead.size(),(unsigned long long)memo,(unsigned long long)transitions,sec);
 for(unsigned k=0;k<=10;k++) std::printf("k=%u states=%llu separation_prunes=%llu\n",k,(unsigned long long)bydepth[k],(unsigned long long)pruned[k]);
 if(found) for(auto i=witness.rbegin();i!=witness.rend();++i) std::puts(i->c_str());
 if(argc>2 && !found) {
  std::ofstream out(argv[2]);
  for(State const&t:dead) { out << unsigned(t.k); for(unsigned i=0;i<t.n;i++) out << ' ' << t.w[i]; out << '\n'; }
 }
 return found?1:0;
}
