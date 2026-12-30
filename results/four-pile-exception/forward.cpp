// Independent forward check. Populate each larger board's set of reachable
// labels by pushing accepted labels from smaller boards. C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

int main() {
    constexpr int limit=239, width=limit+1;
    auto row=[](int b,int c,int d) {return (d*width+c)*width+b;};
    vector<int> base(width*width*width,-1);
    int count=0;
    for(int d=0;d<=limit;d++)
        for(int c=0;c<=d && d+c<=limit;c++)
            for(int b=0;b<=c && d+c+b<=limit;b++) {
                base[row(b,c,d)] = count;
                count += 1+min(b,limit-b-c-d);
            }
    vector<uint16_t> seen(count);
    vector<array<int,4>> hits;
    int peak=0, upTo173=0, at173=0;
    for(int d=0;d<=limit;d++)
        for(int c=0;c<=d && d+c<=limit;c++)
            for(int b=0;b<=c && d+c+b<=limit;b++)
                for(int a=0;a<=b && d+c+b+a<=limit;a++) {
                    int u=base[row(b,c,d)]+a;
                    int value=countr_one(seen[u]);
                    if(value>15) return 2;
                    if(a+b+c+d<=173) upTo173++;
                    if(value==15) {
                        peak++;
                        if(a+b+c+d<=173) at173++;
                        if(!(a%2 && b%2==0 && c%2==0 && d%2==0 &&
                             b>a && c>a+b && d>a+b+c))
                            hits.push_back({a,b,c,d});
                    }
                    for(unsigned m=1;m<16;m++) {
                        int w=a+(m&1), x=b+((m>>1)&1), y=c+((m>>2)&1), z=d+(m>>3);
                        if(w+x+y+z>limit || w>x || x>y || y>z) continue;
                        int v=base[row(x,y,z)]+w;
                        if(v<=u || v>=count) return 3;
                        seen[v] |= static_cast<uint16_t>(1u<<value);
                    }
                }
    cout<<"Through 173: "<<upTo173<<" boards, "<<at173<<" maxima.\n";
    cout<<"Through 239: "<<count<<" boards, "<<peak<<" maxima.\n";
    for(auto p:hits)cout<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<p[3]<<"\n";
    return hits==vector<array<int,4>>{{15,38,56,64},{23,56,67,93}} &&
        peak==134627 && count==6202690 ? 0 : 1;
}
