// C++17. Standalone finite certificate for 1 <= m <= 100000000.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

void check(bool ok) { if(!ok) throw runtime_error("certificate failure"); }
using Counts=vector<uint16_t>;

// Initial segment: explicit subsets, ordinary ordered pairs reduced modulo m.
void small() {
    int peak=0;
    for(int m=1;m<=4549;++m) {
        vector<int> A,r(m);
        for(int x=0;x<min(m,36);++x) A.push_back(x);
        for(int j=1;36*j-j*j/80<m;++j) A.push_back(36*j-j*j/80);
        for(int x:A) for(int y:A) ++r[(x+y)%m];
        check(*min_element(r.begin(),r.end())>0);
        peak=max(peak,*max_element(r.begin(),r.end()));
    }
    check(peak<=60);
    printf("initial 1 4549 %d\n",peak);
}

array<int,4> coeff(int p) {
    check(13<=p && p<=1850);
    for(int j=2;j*j<=p;++j) check(p%j);
    vector<int> s(p,-1);
    for(int j=1;j<p;++j) s[j*j%p]=1;
    for(int a=1;a+3<=p/2;++a) {
        if(s[a]*s[a+1]*s[a+2]*s[a+3]==1) continue;
        if(s[a]*s[a+2]==-1) return {a,a+1,a+2,a+3};
        return {a+3,a+2,a+1,a};
    }
    throw runtime_error("no coefficients");
}

// Translate the fixed union by floor(3P/2) to make its sums nonnegative.
Counts histogram(int p,int H,int shift,int b=0) {
    auto a=coeff(p);
    int Q=9*p,P=Q*p,u=(Q-1)/2;
    check(3*P<=H && H<=4*P);
    const vector<int> E[]={{-2,-1,0},{2,3,4},{6,9},{10,13}};
    const int width[]={4*(H-P),4*P+2*H,12*P,12*P};
    vector<int> A;
    for(int i=0;i<4;++i) {
        int k=1;
        while(k*a[i]%p!=1) ++k;
        for(int x=0;x<p;++x) for(int e:E[i]) {
            int f=int(1LL*k*(x-b*i)*(x-b*i)%p);
            int r=int(((1LL*u*(x+p*e+Q*f)+shift)%P+P)%P);
            for(int X=r-2*P;X<2*P;X+=P) {
                int d=abs(8*X-1);
                if(d<width[i] && (i<2 || d>4*P)) A.push_back(X+3*P/2);
            }
        }
    }
    sort(A.begin(),A.end());
    A.erase(unique(A.begin(),A.end()),A.end());
    // At a fixed sum each first element has at most one partner.
    check(!A.empty() && A.front()>=0 && A.back()<3*P && A.size()<65536);
    Counts r(6*P);
    // Group nearby sums to improve memory locality. Each unordered pair
    // occurs once in this loop and contributes both orders if distinct.
    const int B=1<<17, n=int(A.size());
    for(int i=0;i<n;) {
        int stop=int(lower_bound(A.begin()+i,A.end(),A[i]+B)-A.begin());
        for(int j=0;j<stop;) {
            int end=int(lower_bound(A.begin()+j,A.begin()+stop,A[j]+B)-A.begin());
            for(int x=i;x<stop;++x) {
                auto t=r.data()+A[x];
                for(int y=j;y<min(x,end);++y) t[A[y]]+=2;
            }
            j=end;
        }
        i=stop;
    }
    for(int x:A) ++r[2*x];
    return r;
}

// For these small windows directly fold all possible lifts, including
// triples when m < 3P. Duplicates after reduction only overcount.
void fold() {
    int L=4550;
    const int data[][3]={{13,6084,76},{17,7803,0},{17,10404,975},{19,12996,0},
        {23,15711,0},{23,19044,0},{29,24000,0},{29,24977,0},{31,30271,1189},{37,36963,154}};
    for(auto &row:data) {
        int p=row[0],H=row[1],peak=0;
        auto r=histogram(p,H,row[2]);
        check(int(r.size())<=3*L);
        for(int m=L;m<=H;++m) for(int t=0;t<m;++t) {
            int c=0;
            for(int z=t;z<int(r.size());z+=m) c+=r[z];
            check(c>0 && c<=60);
            peak=max(peak,c);
        }
        printf("fold %d %d %d %d 0 %d\n",p,L,H,peak,row[2]);
        L=H+1;
    }
}

int lower(int p,int H,int b,int extra,bool report_caps) {
    auto r=histogram(p,H,extra-p,b);
    int P=9*p*p,hi[61],lo[61],peak=0;
    fill(hi,hi+61,-1);fill(lo,lo+61,6*P);
    const int start=3*P-1-(H-1)/2;
    check(0<=start && start+H<=6*P);
    int run=0,longest=0,centered=0;
    for(int z=0;z<6*P;++z) {
        int c=r[z];
        run=c?run+1:0;
        if(z==start+H-1) centered=run;
        longest=max(longest,run);
        check(c<=60);
        peak=max(peak,c);
        hi[c]=z;
        lo[c]=min(lo[c],z);
    }
    // A run of H consecutive sums covers every modulus up to H.
    check(longest>=H && centered>=H);
    for(int j=59;j>=1;--j) {
        hi[j]=max(hi[j],hi[j+1]);
        lo[j]=min(lo[j],lo[j+1]);
    }
    int D=3*P;
    for(int j=1;j<=60;++j) D=max(D,hi[j]-lo[61-j]);
    check(D<H);
    if(report_caps) {
        // Extrema of the sets of indices with counts at least j, for j=1,...,60.
        printf("caps %d %d",D+1,H);
        for(int j=1;j<=60;++j) printf(" %d %d",lo[j],hi[j]);
        putchar('\n');
    }
    printf("window %d %d %d %d %d %d\n",p,D+1,H,peak,b,extra-p);
    fflush(stdout);
    return D+1;
}

int main(int argc,char **argv) {
    const bool report_caps=argc==2 && string(argv[1])=="--caps";
    check(argc==1 || report_caps);
    small();fold();
    int H=100000000;
    const int windows[][3]={
        {1811,0,0},{1783,0,0},{1759,0,0},{1753,0,0},{1741,0,0},
        {1747,0,0},{1709,427,0},{1693,564,0},{1663,1,0},{1657,0,0},
        {1637,409,0},{1619,809,0},{1597,0,0},{1579,1,0},{1567,391,0},
        {1543,1,0},{1523,0,0},{1511,755,0},{1487,371,0},{1471,2,0},
        {1447,0,0},{1429,476,0},{1423,0,0},{1409,352,0},{1399,349,0},
        {1373,0,0},{1361,340,0},{1361,272,0},{1327,0,0},{1303,325,0},
        {1289,0,0},{1277,1,0},{1259,314,0},{1237,618,0},{1223,0,0},
        {1201,1,0},{1193,0,0},{1171,0,0},{1151,287,0},{1151,0,0},
        {1117,279,0},{1093,1,0},{1069,0,0},{1061,1,0},{1039,519,0},
        {1031,0,0},{1013,0,0},{997,0,0},{983,245,0},{967,0,0},
        {953,0,0},{941,0,0},{929,0,0},{919,1,0},{907,0,0},
        {887,0,0},{877,219,0},{853,213,0},{839,0,0},{827,0,0},
        {809,0,0},{797,199,0},{787,0,0},{769,0,0},{751,0,0},
        {739,1,0},{727,0,0},{709,177,0},{691,0,0},{677,1,0},
        {673,0,0},{659,0,0},{641,0,0},{641,0,0},{631,0,0},
        {617,154,0},{599,0,0},{593,0,0},{577,144,0},{563,0,0},
        {557,0,0},{541,0,0},{541,0,0},{521,0,0},{521,0,0},
        {509,0,0},{503,125,0},{487,0,0},{479,0,0},{467,0,0},
        {457,0,0},{449,0,0},{439,0,0},{431,0,0},{421,0,0},
        {419,104,0},{409,0,0},{397,0,0},{389,0,0},{379,0,0},
        {373,0,0},{367,0,0},{359,0,0},{347,0,0},{337,0,0},
        {331,0,0},{317,0,0},{307,0,0},{307,0,0},{293,0,0},
        {281,0,0},{277,0,0},{271,0,0},{269,0,0},{263,0,0},
        {257,0,0},{251,0,0},{239,0,0},{229,0,0},{223,0,0},
        {223,55,0},{211,0,0},{199,0,0},{191,0,0},{191,0,0},
        {179,0,0},{173,0,0},{167,0,0},{163,0,0},{157,0,0},
        {151,0,0},{149,0,0},{139,0,0},{137,0,0},{131,0,0},
        {127,0,0},{127,31,0},{127,31,0},{127,31,0},{127,0,0},
        {113,0,7182},{107,0,0},{101,0,0},{97,0,2646},{89,2,0},
        {83,20,0},{79,0,0},{71,17,0},{67,0,0},{61,15,0},
        {59,0,0},{53,0,0},{53,0,0},{47,0,0},{43,0,0},
        {41,0,0},{37,0,0}};
    for(auto &row:windows) H=lower(row[0],H,row[1],row[2],report_caps)-1;
    check(H==36963);
    puts("PASS 1..100000000");
}
