/* Approximate obstacle, red-black projected Gauss-Seidel with overrelaxation. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#if defined(_WIN32)
# define API __declspec(dllexport)
#else
# define API
#endif
#define MAX(a,b) ((a)>(b)?(a):(b))
#define MIN(a,b) ((a)<(b)?(a):(b))
API double smooth(int n,double *u,const double *xp,const double *yp,const double *O,const double *r,
                  int it,double w,double tol, double *ret) {
  int N=n+1, P=N*N;
  double err=0;
  for(int l=0;l<it;l++){
    int test=(l%12==11 || l==it-1);
    if(test)err=0;
    for(int par=0;par<2;par++){
      for(int i=0;i<n;i++) {
        double xl=xp[i],xr=xp[i+N],obs=O[i];
        int ip=i? -P:P;
        for(int j=0;j<=n;j++) {
          double yl=yp[j],yr=yp[j+N], d=16+xl+xr+yl+yr;
          int jp=j?-N:N, jr=j<n?N:-N;
          double *p=u+i*P+j*N;
          const double *b=r+i*P+j*N;
          for(int k=(i+j+par)&1;k<=n;k+=2) {
            double zl=yp[k],zr=yp[k+N],cur=p[k];
            double t=(b[k]+xl*p[k+ip]+xr*p[k+P]+yl*p[k+jp]+yr*p[k+jr]+
                      zl*p[k==0?1:k-1]+zr*p[k==n?n-1:k+1])/(d+zl+zr);
            if(test) {
              double a=fabs(MIN(t,obs)-cur);
              if(a>err)err=a;
            }
            p[k]=MIN(obs,cur+w*(t-cur));
          }
        }
      }
    }
    if(test && err<=tol){*ret=l+1;return err;}
  }
  *ret=it;
  return err;
}

/* Optional coarse-level correction of the approximate obstacle equation.
   The proof uses only the arrays after the last sweep. */
API void defect(int n, const double *u,const double *xp,const double *yp,
                const double *rhs,const double *O,double *c,double *m) {
    int N=n+1,P=N*N;
    for(int i=0;i<n;i++)for(int j=0;j<=n;j++)for(int k=0;k<=n;k++){
        int a=i*P+j*N+k;
        double x=u[a];
        double f=16*x+xp[i]*(x-u[i?a-P:a+P])+xp[i+N]*(x-u[a+P])+
                 yp[j]*(x-u[j?a-N:a+N])+yp[j+N]*(x-u[j<n?a+N:a-N])+
                 yp[k]*(x-u[k?a-1:a+1])+yp[k+N]*(x-u[k<n?a+1:a-1]);
        double t=rhs[a]-f;
        c[a]=f;
        m[a]=x>=O[i]?MIN(t,0.):t;
    }
}
API void coarsen(int n,const double *u,double *v){
    int N=n+1,P=N*N,M=n/2+1;
    for(int i=0;i<n;i+=2) for(int j=0;j<=n;j+=2) for(int k=0;k<=n;k+=2){
        int a=i*P+j*N+k;
        double t=0;
        for(int dx=-1;dx<=1;dx++)for(int dy=-1;dy<=1;dy++){
            int s=a+(i?dx:abs(dx))*P+(j?(j<n?dy:-abs(dy)):abs(dy))*N;
            t+=(2-abs(dx))*(2-abs(dy))*(2*u[s]+u[k?s-1:s+1]+u[k<n?s+1:s-1]);
        }
        v[(i/2*M+j/2)*M+k/2]=t/64;
    }
}
API void refine(int n,double *u,const double *v,const double *O){
    int N=n+1,P=N*N,M=n/2+1;
    for(int i=0;i<n;i++)for(int j=0;j<=n;j++)for(int k=0;k<=n;k++){
        int a=i*P+j*N+k;
        int b=(i/2*M+j/2)*M+k/2;
        int l=i%2*M*M,r=j%2*M,z=k%2;
        double t=((v[b]+v[b+z])+(v[b+r]+v[b+r+z]))+
                 ((v[b+l]+v[b+l+z])+(v[b+l+r]+v[b+l+r+z]));
        u[a]=MIN(O[i],u[a]+t*.125);
    }
}


static inline void diff2(const double *p,int L,double *t,double a) {
  double u=p[0]-p[L],v=p[L]-p[2*L],w=p[2*L]-p[3*L];
  double g=a*(u-v),h=a*(v-w);
  t[0]+=g;
  t[L]+=(2*g+h)/3;
  t[2*L]+=(g+2*h)/3;
  t[3*L]+=h;
}

/* Integral divided by volume. z is a Bernstein majorant of O-V-eta*g.
   p is a Bernstein majorant of the signed residual, before taking the
   positive part. Nonnegative Bernstein weights integrate to 1/64. */
static void half(const double *p,double *l,double *r,int d) {
    for(int b=0;b<64;b+=4*d) for(int k=b;k<b+d;k++){
        double a=p[k],c=p[k+d],e=p[k+2*d],g=p[k+3*d];
        double h=(a+c)*.5,j=(c+e)*.5,m=(e+g)*.5;
        double u=(h+j)*.5,v=(j+m)*.5;
        l[k]=a; l[k+d]=h; l[k+2*d]=u; l[k+3*d]=(u+v)*.5;
        r[k]=(u+v)*.5; r[k+d]=v; r[k+2*d]=m; r[k+3*d]=g;
    }
}
static double cut(const double *p,const double *z,int depth) {
    double hi=-1.e20,lo=1.e20,sum=0.,ps=0.,pmax=-1.e20;
    for(int t=0;t<64;t++) {
        hi=MAX(hi,z[t]);
        lo=MIN(lo,z[t]);

        pmax=MAX(pmax,p[t]);
        sum+=MAX(0.,p[t]);
        ps+=fabs(p[t]);
    }
    if(hi<0.||pmax<=0.)return 0.;
    if(depth==0||lo>=0.||ps<1.e-3)return sum;
    double best=-1.; int dir=1;
    for(int d=1;d<=16;d*=4) {
        double a=0.;
        for(int c=0;c<64;c+=4*d) for(int k=c;k<c+d;k++)
            a=MAX(a,fabs(z[k+3*d]-z[k]));
        if(a>best){dir=d;best=a;}
    }
    double aa[64],ab[64],ba[64],bb[64];
    half(p,aa,ab,dir);
    half(z,ba,bb,dir);
    return .5*(cut(aa,ba,depth-1)+cut(ab,bb,depth-1));
}

API void audit(int n, double *x,double *y,const double *C,const double *G,const double *O,const double *F,
               const double *E,const double *R,const double *W,double *S,const double *eta) {
 const int N=n+1;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
  int no=(i*N+j)*N+k;
  double dx=x[i+1]-x[i],dy=y[j+1]-y[j],dz=y[k+1]-y[k];
  double *s=S+12*i;
  double weight=W[(i*n+j)*n+k]*dx*dy*dz/8.;
  double B[64],D[64];
  for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
    const double *t=C+8*(no+(a>>1)*N*N+(b>>1)*N+(c>>1));
    double U=a==1?dx/3:a==2?-dx/3:0;
    double V=b==1?dy/3:b==2?-dy/3:0;
    double L=c==1?dz/3:c==2?-dz/3:0;
    int e=16*a+4*b+c;
    B[e]=(((t[0]+U*t[1])+V*(t[2]+U*t[3]))+L*((t[4]+U*t[5])+V*(t[6]+U*t[7])));
    D[e]=8*B[e];
  }
  for(int a=0;a<4;a++)for(int b=0;b<4;b++){
    int t=4*a+b;diff2(B+t,16,D+t,-3/(dx*dx));
    t=16*a+b;diff2(B+t,4,D+t,-3/(dy*dy));
    t=16*a+4*b;diff2(B+t,1,D+t,-3/(dz*dz));
  }
  double pos=0,neg=0,gap=-10.,ex=-10.,minimum=10.;
  double f1=0,f2=0;
  for (int a=0;a<4;a++) {
      f1=MAX(f1,fabs(F[4*j+a]));
      f2=MAX(f2,fabs(F[4*k+a]));
  }
  double eg=E[2*i],eo=E[2*i+1];
  double es=(R[j]*f2+R[k]*f1+R[j]*R[k])*.875*(G[4*i+3]+eg)+eg*(.125+.875*f1*f2);
  double round=(1./(dx*dx)+1./(dy*dy)+1./(dz*dz))*8.e-13 + 1.e-8;
  for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
    int e=16*a+4*b+c;
    double g=G[4*i+a],f=(.125+.875*F[4*j+b]*F[4*k+c])*g;
    double t=D[e]-f;
    D[e]=es+round-t;
    double z=(O[4*i+a]-B[e])/g;
    gap=MAX(z,gap);
    minimum=MIN(z,minimum);
    ex=MAX(-z,ex);
    pos+=MAX(t,0.);
    neg+=MAX(-t,0.);
  }
  double ec=eo+eg*.01+5.e-12;
  if(ex+ec>s[0])s[0]=ex+ec;
  s[1]+=weight*pos;
  s[2]+=weight*es*64;
  s[3]+=weight*round*64;
  for(int a=0;a<5;a++){
      if(gap+ec>eta[a]){
            double added=neg+64*(es+round);
            if(minimum-ec<eta[a] && neg>.001){
               double z[64];
               for(int m=0;m<64;m++)
                   z[m]=O[4*i+m/16]-B[m]-eta[a]*G[4*i+m/16]+ec;
               added=cut(D,z,7);
            }
            s[4+a]+=weight*added;
      }
  }
  if(i==n-1) {
      for(int p=48;p<64;p++){
         double g=(O[4*i+3]-B[p])/G[4*i+3]+ec;
         s[10]=MAX(s[10],g);
      }
  }
  s[11]+=1.;
 }
}


/* Exit lattice on the positive half-line. The end faces always stop.
   Entries of pay are proven upper bounds. The recurrence is monotone. */
API void upper(int n,int steps,int groups,const int *ends,const double *pay,
               const double *g,const double *obs,double p,double *a,double *b) {
   int r=groups-1;
   for(int j=steps-1;j>=0;--j) {
      while(r>0 && j<ends[r-1]) r--;
      b[0]=MIN(obs[0],pay[r]*g[0]+(2*p)*a[1]);
      for(int i=1;i<n;i++) {
         double t=pay[r]*g[i]+p*(a[i-1]+a[i+1]);
         b[i]=MIN(obs[i],t);
      }
      b[n]=obs[n];
      double *tmp=b;b=a;a=tmp;
   }
}
