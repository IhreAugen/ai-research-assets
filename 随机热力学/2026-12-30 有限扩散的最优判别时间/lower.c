/* Positive, non-periodic convolution. y has indices 0,...,N.
   Extend y by zero outside that range and reflect evenly at zero.
   Symmetric kernel has indices 0,...,M, inclusive. */
#include <stddef.h>
#if defined(_WIN32)
# define API __declspec(dllexport)
#else
# define API
#endif
API void lower(int n,int m,int steps,const double *pay,const double *kernel,
               const double *g,const double *obs,double *a,double *b) {
    for(int j=steps-1;j>=0;j--){
        for(int i=0;i<=n;i++){
            b[i]=a[i]*kernel[0]+pay[j]*g[i];
        }
        for(int k=1;k<=m;k++){
            double mass=kernel[k];
            int l=k-n>0?k-n:0,h=k<=n?k:n+1;
            if(!mass)continue;
            for(int i=l;i<h;i++)b[i]+=mass*a[k-i];
            for(int i=k;i<=n;i++)b[i]+=mass*a[i-k];
            for(int i=0;i<=n-k;i++)b[i]+=mass*a[i+k];
        }
        for(int i=0;i<=n;i++){
            b[i]=b[i]<obs[i]?b[i]:obs[i];
        }
        double *tmp=b;b=a;a=tmp;
    }
}
