/* Count possible placements of unclaimed labels. All values above B are
   equivalent for the purpose of assigning values <= B. Truncate there. */
#include <stdint.h>
#include <stddef.h>
#ifndef LEAN_STANDALONE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#else
/* Lean's bundled 64-bit Windows compiler provides the CRT without its headers. */
extern int printf(const char*, ...);
extern int fflush(void*);
extern int atoi(const char*);
extern void *calloc(size_t,size_t);
extern void *memcpy(void*,const void*,size_t);
#endif
typedef uint64_t U;
static inline U mask(int i){ return (U)1 << (i&63); }

#ifdef CHECK_ORDER
#include "order.h"
#endif

int main(int argc,char**argv) {
    int B=argc>1?atoi(argv[1]):2048;
    if(B<3||B>125000)return 2;
    int words=1+B/64;
    U *C=calloc((size_t)(B+1)*words,sizeof(U)), *seeds=calloc(words,sizeof(U)), *seen=calloc(words,sizeof(U));
    int *H=calloc(B+2,sizeof(int)), *state=calloc(B+2,sizeof(int)), *d=calloc(B+1,sizeof(int));
    if(!C||!seeds||!seen||!H||!state||!d)return 3;
    for(int x=1;x<=B;x++)H[x]=x;
    *seeds=1;
#ifdef CHECK_ORDER
    U *history=calloc((size_t)(B+1)*words,sizeof(U));
    if(!history)return 3;
#endif
    int claims=0, starts=0, last=0, worst=0,dec=0,stair=0,maxsame=0;
    U pairs=0,eq=0,off=0;
    unsigned long long inv=0;
    for(int r=0;r<=B&&claims<B;r++){
        /* Compare neighbors among unresolved labels before changing row r. */
        int prev=0, first=0, same=0;
        for(int x=r+1;x<=B;x++)if(!state[x]){
            if(prev){
                pairs++;
                int delta=H[prev]-H[x];
                if(delta>0){
                    inv++;
                    if(inv<8||delta>worst||H[x]<=5)
                        printf("HOLE r=%d p=%d y=%d hp=%d hy=%d\n",r,prev,x,H[prev],H[x]);
                    if(delta>worst)worst=delta;
                }
                if(!delta){eq++;same++; if(same>maxsame)maxsame=same;}
                else same=0;
            }
            prev=x; if(!first)first=x;
        }
        /* A cell in an unfrozen row has f(t,r) >= t. Start the word scan at t. */
        memcpy(seen,seeds,words*sizeof(U));
        for(int t=r;t<=B;t++){
            int o=t>>6,k=o;
            U *here=C+(size_t)t*words;
            U can=~(seen[o]|here[o]) & (0xffffffffffffffffULL<<(t&63));
            while(!can && ++k<words)can=~(seen[k]|here[k]);
            int x=can ? k*64+__builtin_ctzll(can) : B+1;
            if(x>B)x=B+1;
            if(t==r){
                d[r]=x;
                if(x<=B){
                    if(x<=r||state[x]){printf("BAD %d %d\n",r,x);return 11;}
                    seeds[x>>6]|=mask(x); state[x]=r+1;claims++;
                }
                /* Remove column r for the labels above the diagonal value. */
                for(int v=x+1;v<=B;v++)H[v]--;
                if(r>0&&d[r-1]>x){
                    if(d[r-1]-x>worst&&d[r-1]-x>1){printf("DROP %d %d %d\n",r,d[r-1],x);}
                    dec++;
                }
            }
            if(x>B)continue;
            if(x==t){
                if(state[x]||H[x]) {printf("INVALID start %d %d:%d H=%d\n",r,x,state[x],H[x]);return 12;}
                if(last>=x){printf("SOURCE INVERSION at %d %d previous=%d\n",r,x,last);off++;}
                if(first<x){printf("UNRESOLVED at %d %d unresolved=%d\n",r,x,first);stair++;}
#ifdef CHECK_ORDER
                record_history(x,B,words,seen,seeds,history);
#endif
                last=x;state[x]=-(r+1);starts++;claims++;here[k]|=mask(x);
                break;
            }
            /* The new row fills the hole for label x at t in (r,x). */
            if(t>r)H[x]--;
            seen[k]|=mask(x);here[k]|=mask(x);
        }
        if(r%4096==0){printf("r=%d d=%d claimed=%d starts=%d ties=%llu inversions=%llu\n",r,d[r],claims,starts,(unsigned long long)eq,inv);fflush(0);}
    }
    int hi=0, gaps=0, *before=calloc(B+2,sizeof(int));
    if(!before)return 3;
    for(int p=1;p<=B;p++){
        before[p]=hi;
        if(state[p]>hi)hi=state[p];
    }
    hi=0;
    for(int p=B;p>=1;p--){
        if(state[p]<0){
            if(hi&&before[p]>hi){gaps++;if(gaps<6)printf("SEPARATING START %d dates %d %d\n",p,hi-1,before[p]-1);}
        } else if(state[p]>0){if(!hi||hi>state[p])hi=state[p];}
    }
    printf("B=%d claims=%d starts=%d comparisons=%llu ties=%llu streak=%d inversions=%llu max=%d source-inv=%llu drops=%d separators=%d\n",B,claims,starts,(unsigned long long)pairs,(unsigned long long)eq,maxsame,inv,worst,(unsigned long long)off,dec,gaps);
#ifdef CHECK_ORDER
    int check=check_deletion(B,words,state,history);
    if(check)return check;
#endif
    if(argc>2)for(int p=1;p<=B;p++)printf("%d %d\n",p,state[p]);
    return claims!=B || inv || off || stair;
}
