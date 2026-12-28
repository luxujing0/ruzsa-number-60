// Standalone C++17 test of the projected two-dimensional construction.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t;
int mod(I x,int m) {return int((x%m+m)%m);}
void check(bool ok) {if(!ok) throw runtime_error("check failed");}
int inv(int a,int p) {
    for(int b=1;b<p;++b) if(mod(I(a)*b,p)==1) return b;
    throw runtime_error("zero denominator");
}
struct Field {
    int n,b;
    array<int,4> a;
    explicit Field(int p) {
        check(p>100);
        for(int i=2;i*i<=p;++i) check(p%i!=0);
        vector<int> sign(p,-1);
        for(int i=1;i<p;++i) sign[i*i%p]=1;
        for(n=2;sign[n]==1;++n) {}
        if(n>=5) a={n,n-1,n-2,n-3};
        else if(n==3||sign[3]==1) a={1,2,3,4};
        else if(sign[5]==-1) a={5,4,3,2};
        else a={4,1,-2,-5};
        if(sign[mod(a[0]*a[2],p)]==1) reverse(a.begin(),a.end());
        check(sign[mod(a[0]*a[2],p)]==-1&&sign[mod(a[1]*a[3],p)]==1);
        for(int x:a)for(int y:a)check(mod(x+y,p)!=0);
        b=mod(I((p+1)/4)*inv(2*a[0],p),p);
    }
};

int cases=0,low=61,high=0;
I total=0;
void run(int p,int d,int V,int m) {
    check(m>0 && m<200000000 && p<=2000);
    Field F(p);
    int Q=9*p-d,K=2*V+1,B=Q*K-2*m; // K=2pg, B=2pH
    check(d>=0 && d<=16 && 264*max(F.n,5)<=p-4);
    bool regionA=3*K>=28*p && 2*K<=19*p;
    bool regionB=5*K>=48*p && K<=10*p;
    check(regionA!=regionB);
    // G=48p*gamma, R=48p times half the outer width.
    int G=regionA?6*(2*B-K+2*p):4*(3*B-21*p+K);
    check(G<=72*p && (regionA?G>=24*p:10*G>=11*48*p));
    int radii[]={72*p,24*p+6*K,12*K-24*p,12*K-24*p};
    const vector<int> E[]={{0,1,2},{4,5,6},{8,11},{12,15}};
    vector<int> A;
    for(int i=0;i<4;++i) {
        int k=inv(F.a[i],p),R=radii[i];
        for(int x0=0;x0<p;++x0) for(int e:E[i]) {
            int x=x0+p*e,r=mod(I(k)*(x0-i*F.b)*(x0-i*F.b),p);
            // 0<=x<16p and -2<S<7, so this includes all y=r+jp.
            for(int j=-12;j<=7;++j) {
                int y=r+j*p,D=abs(48*y+24*x-1-i*G);
                check(D!=R&&D!=R-48*p);
                if(D<R && (i<2 || D>R-48*p)) A.push_back(mod(y-I(V)*x,m));
            }
        }
    }
    int labelled=int(A.size());
    sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());
    int n=int(A.size());
    // One byte per ordinary sum. Checking total mass detects overflow,
    // since every wrap would decrease the total by a multiple of 256.
    vector<uint8_t> r(2*m);
    const int span=1<<16;
    for(int i=0;i<n;){
        int stop=int(lower_bound(A.begin()+i,A.end(),A[i]+span)-A.begin());
        for(int j=0;j<stop;){
            int end=int(lower_bound(A.begin()+j,A.begin()+stop,A[j]+span)-A.begin());
            for(int u=i;u<stop;++u){
                auto t=r.data()+A[u];
                for(int v=j;v<min(u,end);++v) t[A[v]]+=2;
            }
            j=end;
        }
        i=stop;
    }
    for(int a:A) ++r[a+a];
    I mass=0;
    int mn=0,mx=0;
    for(int t=0;t<m;++t){
        int c=int(r[t])+r[m+t];
        check(1<=c && c<=60);
        mass+=c;
        r[t]=uint8_t(c);
        if(c<r[mn]) mn=t;
        if(c>r[mx]) mx=t;
    }
    check(mass==I(n)*n);
    // Count also the interior lifts near a horizontal carry boundary.
    int edgeLo=255,edgeHi=0,edgeCount=0;
    for(int e=1;e<=8;++e) for(int s=-100;s<=100;++s) {
        int X=e*p+s;
        for(int y=-X/2;y<=V+1-X/2;++y) {
            int T=24*y+12*X-1; // 24pT
            if(T<0||T>=12*K) continue;
            int v=r[mod(y-I(V)*X,m)];
            edgeLo=min(edgeLo,v);edgeHi=max(edgeHi,v);++edgeCount;
        }
    }
    printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        p,d,V,m,F.n,F.a[0],F.a[1],F.a[2],F.a[3],F.b,labelled,n,r[mn],mn,r[mx],mx,edgeCount,edgeLo,edgeHi);
    fflush(stdout);
    check(r[mn]>=1&&r[mx]<=60);
    low=min(low,int(r[mn]));high=max(high,int(r[mx]));total+=m;++cases;
}
int main(){
    puts("p d V m n a0 a1 a2 a3 b labelled size min tmin max tmax edgeCount edgeMin edgeMax");
    // Alternate the near-extreme g values, both d endpoints,
    // and both endpoints of the modulus interval.
    for(auto [p,d]:vector<pair<int,int>>{{1327,0},{1367,16},{1373,0},{1459,16}}) {
        int Q=9*p-d;
        int a=d?((19*p/2-1)|1):(((28*p+2)/3)|1);
        int b=d?(((48*p+4)/5)|1):10*p-1;
        run(p,d,a/2,((2*Q-1)*a-10*p+3)/4);
        run(p,d,a/2,((2*Q-1)*a-2*p)/4);
        run(p,d,b/2,int(((15LL*Q+5)*b-195*p+29)/30));
        run(p,d,b/2,int(((15LL*Q+5)*b-171*p)/30));
    }
    run(1493,7,7446,100000001);
    run(1637,4,8130,119746461);
    printf("PASS cases=%d residues=%lld min=%d max=%d\n",cases,(long long)total,low,high);
}
