/* Interval verifier for the genus-two minimum.
   Binary64 round-to-nearest, strict semantics. No libm approximations.
   Each operation pads a midpoint-radius or directed interval explicitly. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <float.h>
#include <fenv.h>
#include <string.h>
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error Use strict binary64 without NDEBUG
#endif
static void bad(const char *reason){fprintf(stderr,"rejected: %s\n",reason);exit(2);}
#define CHECK(p) do{if(!(p))bad(#p);}while(0)
typedef struct {double v,r;} I;
static inline I exact(double x){return (I){x,0};}
static inline I ball(double x,double r){return (I){x,r};}
/* Positive upper arithmetic, with a guard for gradual underflow.
   All working magnitudes are finite on this input. */
static inline double up(double x){return x*0x1.0000000000008p0+0x1p-980;}
static inline double add(double x,double y){return up(x+y);}
static inline double mul(double x,double y){return up(x*y);}
static inline double lo(I x){double z=x.v-x.r;return z-fabs(z)*0x1p-50-0x1p-980;}
static inline double hi(I x){double z=x.v+x.r;return z+fabs(z)*0x1p-50+0x1p-980;}
static inline double mag(I x){return up(fabs(x.v)+x.r);}
static inline I neg(I x){return ball(-x.v,x.r);}
static inline I plus(I x,I y){
    double v=x.v+y.v;
    return ball(v,up((x.r+y.r)+fabs(v)*0x1p-51));
}
static inline I minus(I x,I y){return plus(x,neg(y));}
static inline I scale(I x,double y){
    double v=x.v*y;
    return ball(v,up(x.r*fabs(y)+fabs(v)*0x1p-51));
}
static inline I times(I x,I y){
    double v=x.v*y.v;
    return ball(v,up((x.r*fabs(y.v)+y.r*(fabs(x.v)+x.r))+fabs(v)*0x1p-51));
}
static inline I recip(I x){
    double a=lo(x);
    CHECK(a>0);
    double v=1/x.v;
    return ball(v,up(x.r*v/a+v*0x1p-51));
}
static inline I sqr(I x){return times(x,x);}
static inline I unit(double x){return ball(x,0x1p-50);}
static inline double min2(double a,double b){return a<b?a:b;}
static inline double max2(double a,double b){return a>b?a:b;}
#define P unit(0x1.921fb54442d18p+2)
#define A unit(0x1.0361d9d55bc74p-3)
#define Z unit(0x1.33ba004f00621p+0)
#define K plus(unit(0x1.0a2b23f3bab74p-1),exact(0x1p-24)) /* 3 log(2) / 4 + gap */
#define ONE exact(1)
#define PI6 times(P,recip(exact(12)))
static inline I expneg(I x){
    /* Input is already multiplied by 2pi and 0<=x<10.
       Degree 14 after division by 16, remainder below 1e-14. */
    CHECK(lo(x)>-1e-9&&hi(x)<10);
    I y=scale(x,-.0625),z=ONE;
    for(int j=14;j>=1;j--) z=plus(ONE,times(y,times(z,recip(exact(j)))));
    z.r=add(z.r,1e-14);
    for(int j=0;j<4;j++)z=sqr(z);
    return z;
}
static void phase(double x,I *c,I *s){
    int m=(int)(4*x+16.5)-16;
    I t=times(P,minus(exact(x),exact(.25*m)));
    CHECK(mag(t)<.786);
    I a=neg(sqr(t)),u=ONE,v=ONE;
    for(int j=8;j>=1;j--){
        u=plus(ONE,times(a,times(u,recip(exact((2*j)*(2*j-1))))));
        v=plus(ONE,times(a,times(v,recip(exact((2*j)*(2*j+1))))));
    }
    v=times(v,t);
    u.r=add(u.r,1e-16);v.r=add(v.r,1e-16);
    switch(((unsigned)m)&3){
        case 0:*c=u;*s=v;return;
        case 1:*c=neg(v);*s=u;return;
        case 2:*c=neg(u);*s=neg(v);return;
        default:*c=v;*s=neg(u);return;
    }
}
typedef struct {int i,j,h,m;I c;} Step;
static Step terms[3000];
static int idx[17];
static double tail[17],dtail[17];
/* Unsigned integer mantissa and binary exponent, exact reconstruction. */
static double dyadic(FILE *f){
    unsigned long long v;int e;
    CHECK(fscanf(f,"%llu%d",&v,&e)==2 && v<=(1ULL<<53) && e>=-200 && e<=120);
    uint64_t bits=((uint64_t)(1023+e))<<52;
    double w;
    memcpy(&w,&bits,8);
    return w*(double)v;
}
static void read_terms(void){
    FILE *f=fopen("modes.txt","rb");
    int n,num;
    CHECK(f && fscanf(f,"%d%d",&n,&num)==2 && n==16 && num==2584);
    for(int j=0;j<=16;j++){
        tail[j]=dyadic(f); dtail[j]=dyadic(f);
        CHECK(tail[j]>0 && tail[j]<1 && dtail[j]>0);
    }
    int last=0;
    for(int k=0;k<num;k++){
        Step *s=terms+k; int sign;
        CHECK(fscanf(f,"%d%d%d%d%d",&s->i,&s->j,&s->h,&s->m,&sign)==5);
        int z=s->i+s->j;
        CHECK(s->i>=0 && s->j>=0 && z>=1 && z<=16 && abs(s->h)<=z && abs(sign)==1);
        CHECK(s->m==4*s->i*s->j-s->h*s->h);
        double x=dyadic(f);
        s->c=ball(sign*x,x*0x1p-50);
        CHECK(z>=last && z<=last+1 && x>0);
        last=z;
        idx[z]=k+1;
    }
    CHECK(fclose(f)==0 && idx[16]==num);
}
typedef struct {double l[6],h[6];} Box;
typedef struct {double x[6],r[6];I b[6];} Cube;
static inline int order(Box *b){
    b->h[0]=min2(b->h[0],b->h[1]);
    b->h[2]=min2(b->h[2],b->h[0]/2);
    b->l[0]=max2(b->l[0],2*b->l[2]);
    b->l[1]=max2(b->l[1],b->l[0]);
    for(int i=0;i<3;i++)if(b->l[i]>b->h[i])return 0;
    return 1;
}
static Cube enclose(Box b){
    Cube g;
    for(int i=0;i<6;i++){
        double mid=(b.l[i]+b.h[i])*.5;
        g.x[i]=mid;
        g.r[i]=up(max2(mid-b.l[i],b.h[i]-mid));
        g.b[i]=ball(mid,g.r[i]);
    }
    return g;
}
static inline int inside_unit(I x,I y){
    return add(mul(mag(x),mag(x)),mul(mag(y),mag(y)))<1;
}
/* Necessary conditions from the Siegel domain. */
static int outside(Cube w){
    I *x=w.b;
    if(inside_unit(x[0],x[3])||inside_unit(x[1],x[4]))return 1;
    I v=minus(plus(x[3],x[4]),scale(x[5],2)),u=minus(plus(x[0],x[1]),scale(x[2],2));
    int shift=(int)(4.5+v.v)-4;
    if(inside_unit(minus(v,exact(shift)),u))return 1;
    for(int j=0;j<8;j++){
        I X=(j&1)?plus(x[3],exact(x[3].v>0?-1:1)):x[3];
        I Y=(j&2)?plus(x[4],exact(x[4].v>0?-1:1)):x[4];
        I T=(j&4)?minus(x[5],ONE):x[5];
        I re=minus(minus(times(X,Y),times(x[0],x[1])),minus(sqr(T),sqr(x[2])));
        I im=minus(plus(times(X,x[1]),times(Y,x[0])),scale(times(T,x[2]),2));
        if(inside_unit(re,im))return 1;
    }
    return 0;
}
static int local(Cube w){
    const double y[6]={0x1.e2b7dddfefa66p-1,0x1.e2b7dddfefa66p-1,0x1.e2b7dddfefa66p-2,
        -0x1.5555555555555p-2,-0x1.5555555555555p-2,0x1.5555555555555p-2};
    for(int j=0;j<6;j++)if(mag(minus(w.b[j],unit(y[j])))>.00099)return 0;
    return 1;
}
/* Record the tightest accepted example for each order and rule.
   This diagnostic is never consulted for pruning. */
typedef struct {Box b;Cube w;double margin;int idx;long long used;} Witness;
static Witness table[17][3];
static int logging;
static int accept(int type,int N,int index,Box b,Cube w,double gap){
    CHECK(isfinite(gap)&&gap>0);
    if(logging){
        Witness *z=&table[N][type-1];
        if(!z->used || z->margin>gap){
            z->b=b;z->w=w;z->margin=gap;z->idx=index;
        }
        z->used++;
    }
    return type;
}
static void write_examples(void){
    FILE *f=fopen("examples.txt","wb");
    CHECK(f);
    for(int n=0;n<=16;n++)for(int j=0;j<3;j++){
        Witness *z=&table[n][j];
        if(!z->used)continue;
        fprintf(f,"%d %d %d %lld %a",n,j+1,z->idx,z->used,z->margin);
        for(int k=0;k<6;k++)fprintf(f," %a %a %a %a",z->b.l[k],z->b.h[k],z->w.x[k],z->w.r[k]);
        fputc(10,f);
    }
    CHECK(fclose(f)==0);
}
/* Enclose F=D*(phi-phi_B-2^(-24)) and its gradient at the center of the box.
   Aggregate row sums of the absolute Hessian with the box radii as weights.
   Bounds for the Fourier tails use only admissible endpoints, not the center. */
static int test(Box b,Cube w,int N,double *score){
    double *r=w.r,*x=w.x;
    I a=exact(x[0]),d=exact(x[1]),c=exact(x[2]),z=PI6,e=scale(z,5);
    I D=minus(times(a,d),sqr(c)),dd[3]={d,a,scale(c,-2)};
    double dh=hi(minus(times(exact(b.h[0]),exact(b.h[1])),sqr(exact(b.l[2]))));
    double Dr=add(add(mul(x[1],r[0]),mul(x[0],r[1])),mul(2*x[2],r[2]));
    double Dr2=add(mul(r[0],r[1]),mul(r[2],r[2])),dr[3]={r[1],r[0],2*r[2]};
    I L=minus(times(z,minus(plus(a,d),c)),K);
    I u=minus(a,c),v=minus(d,c);
    I g=minus(plus(times(L,D),times(A,Z)),times(times(e,c),times(u,v)));
    I grad[6]={minus(plus(times(L,d),times(z,D)),times(e,times(c,v))),
               minus(plus(times(L,a),times(z,D)),times(e,times(c,u))),
               minus(minus(times(dd[2],L),times(z,D)),times(e,minus(times(u,v),times(c,plus(u,v))))),
               exact(0),exact(0),exact(0)};
    I h01=minus(plus(times(z,plus(a,d)),L),times(e,c));
    I h02=minus(neg(times(z,plus(d,scale(c,2)))),times(e,minus(d,scale(c,2))));
    I h12=minus(neg(times(z,plus(a,scale(c,2)))),times(e,minus(a,scale(c,2))));
    I h22=plus(minus(scale(times(z,c),4),scale(L,2)),scale(times(e,minus(plus(a,d),scale(c,3))),2));
    I base[3][3]={{scale(times(z,d),2),h01,h02},{h01,scale(times(z,a),2),h12},{h02,h12,h22}};
    double rows[6]={0},sum=add(add(r[0],r[1]),r[2]);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)
        rows[i]=add(rows[i],mul(add(mag(base[i][j]),mul(i+j==4?16:6,sum)),r[j]));
    /* Powers of the elementary factors at center and upper bounds on the box. */
    I E[3][33],X[3][33],Y[3][33];
    double W[3][33],V[33];
    V[0]=1;
    double high=hi(recip(expneg(scale(P,b.h[2]))));
    double upper=hi(expneg(scale(P,b.l[2])));
    int J=(int)(4.0/b.l[2])+1;
    if(J>32)J=32;
    if(J<8)J=8;
    int maxpow=J>N?J:N;
    for(int j=0;j<3;j++){
        I ce=expneg(scale(P,x[j])),cc,ss;
        phase(x[j+3],&cc,&ss);
        E[j][0]=X[j][0]=ONE;Y[j][0]=exact(0);
        W[j][0]=1;
        double m=hi(expneg(scale(P,b.l[j])));
        for(int n=1;n<=(j==2?maxpow:N);n++){
            W[j][n]=mul(W[j][n-1],m);
            E[j][n]=times(E[j][n-1],ce);
            X[j][n]=minus(times(X[j][n-1],cc),times(Y[j][n-1],ss));
            Y[j][n]=plus(times(X[j][n-1],ss),times(Y[j][n-1],cc));
            if(j==2)V[n]=mul(V[n-1],high);
        }
    }
    I axis=times(times(exact(W[2][J]),exact(upper)),recip(scale(minus(ONE,exact(upper)),J+1)));
    double ax=mul(hi(axis),add(dh,add(1,mul(7,b.h[2]))));
    for(int k=-J;k<idx[N];k++){
        int i,j,h,l;I coeff;double m;
        if(k<0){
            i=0;j=0;h=l=-k;m=-k*k;coeff=neg(recip(exact(l*l*l)));
        }else{
            Step o=terms[k];i=o.i;j=o.j;h=o.h;l=abs(h);coeff=o.c;m=o.m;
        }
        I co=minus(times(X[0][i],X[1][j]),times(Y[0][i],Y[1][j]));
        I si=plus(times(X[0][i],Y[1][j]),times(Y[0][i],X[1][j]));
        I sinl=h<0?neg(Y[2][l]):Y[2][l];
        I cc=minus(times(co,X[2][l]),times(si,sinl));
        I ss=plus(times(si,X[2][l]),times(co,sinl));
        I ec=times(times(E[0][i],E[1][j]),times(coeff,h<0?recip(E[2][l]):E[2][l]));
        I p=times(P,plus(plus(scale(a,i),scale(d,j)),scale(c,h)));
        I B=plus(scale(D,m),times(A,plus(ONE,p))),B1=minus(B,A);
        I ct=times(ec,cc),st=times(ec,ss);
        g=plus(g,times(ct,B));
        I hv[3]={scale(P,i),scale(P,j),scale(P,h)};
        double dy=mul(hi(P),add(add(mul(i,r[0]),mul(j,r[1])),mul(l,r[2])));
        double dx=mul(hi(P),add(add(mul(i,r[3]),mul(j,r[4])),mul(l,r[5])));
        double H=mul(mag(coeff),mul(mul(W[0][i],W[1][j]),h<0?V[l]:W[2][l]));
        double cs=min2(1.,add(mag(cc),dx)),sn=min2(1.,add(mag(ss),dx));
        double bd=add(mul(fabs(m),add(Dr,Dr2)),mul(hi(A),dy));
        double A0=add(mag(B),bd),A1=add(mag(B1),bd),A2=add(mag(minus(B1,A)),bd);
        double md=mul(fabs(m),add(Dr,2*Dr2));
        double F0=mul(H,add(mul(sn,add(mul(A1,dy),md)),mul(cs,mul(A0,dx))));
        double F1=mul(H,add(mul(cs,add(mul(A2,dy),md)),mul(sn,mul(A1,dx))));
        double F2=mul(mul(H,fabs(m)),add(mul(cs,dy),mul(sn,dx))),F3=mul(mul(H,fabs(m)),cs);
        for(int z0=0;z0<3;z0++){
            grad[z0]=plus(grad[z0],times(ct,minus(scale(dd[z0],m),times(hv[z0],B1))));
            grad[z0+3]=minus(grad[z0+3],times(st,times(hv[z0],B)));
            rows[z0]=add(rows[z0],add(mul(F1,mag(hv[z0])),add(
                mul(F2,add(mag(dd[z0]),dr[z0])),mul(F3,dr[z0]))));
            rows[z0+3]=add(rows[z0+3],mul(F0,mag(hv[z0])));
        }
    }
    double linear=0,quad=0,rr=0;
    for(int j=0;j<6;j++){
        linear=add(linear,mul(mag(grad[j]),r[j]));
        score[j]=mul(rows[j],r[j]);
        quad=add(quad,.5*score[j]);
        rr=add(rr,r[j]);
    }
    double rem=add(mul(dh,tail[N]),ax);
    double val=add(linear,add(quad,rem));
    if(lo(g)>val)return accept(1,N,-1,b,w,lo(g)-val);
    /* Stationarity at any possible global minimizer. */
    double err=add(mul(ax,7*(J+4)+10),dtail[N]);
    double stat=add(add(quad,rem),mul(err,rr));
    if(lo(g)>stat && lo(D)>add(Dr,mul(3,Dr2)))return accept(2,N,-1,b,w,lo(g)-stat);
    for(int j=3;j<6;j++)
        if(lo(grad[j])>add(rows[j],err)||hi(grad[j])< -add(rows[j],err))
            return accept(3,N,j,b,w,max2(lo(grad[j]),-hi(grad[j]))-add(rows[j],err));
    return 0;
}
static long long total,leaves[8][96],orders[17];
static int depth;
static void visit(Box b,int level){
    CHECK(level<90);
    total++;
    if(total%500000==0){fprintf(stderr,"processed %lld boxes\n",total);fflush(stderr);}
    if(level>depth)depth=level;
    if(!order(&b)){leaves[0][level]++;return;}
    Cube w=enclose(b);
    if(outside(w)){leaves[1][level]++;return;}
    if(local(w)){leaves[2][level]++;return;}
    int j=0;
    double worst=0,score[6]={0};
    for(int i=0;i<6;i++)worst=max2(worst,w.r[i]);
    if(worst<=.251){
        int N=worst>=.025?3:(worst>=.012?5:(worst>=.004?7:(worst>=.001?9:(worst>=.00025?11:(worst>=.00011?13:16)))));
        orders[N]++;
        int ret=test(b,w,N,score);
        if(ret){leaves[2+ret][level]++;return;}
    }
    double largest=-1;
    for(int i=0;i<6;i++){
        double s=score[i]+w.r[i]*w.r[i];
        if(s>largest){largest=s;j=i;}
    }
    double mid=w.x[j];
    CHECK(mid>b.l[j]&&mid<b.h[j]);
    double high=b.h[j];
    b.h[j]=mid;visit(b,level+1);
    b.h[j]=high;b.l[j]=mid;visit(b,level+1);
}
static void controls(void){
    Box b={{.9428,.9428,.4714,-.33334,-.33334,.33333},
           {.94282,.94282,.47141,-.33333,-.33333,.33334}};
    CHECK(order(&b));
    Cube w=enclose(b);
    CHECK(!outside(w)&&local(w));
    double scores[6]={0};
    CHECK(test(b,w,16,scores)==0);
    for(int i=3;i<5;i++){ b.l[i]=.33333;b.h[i]=.33334; }
    w=enclose(b);
    CHECK(outside(w)&&!local(w));
    CHECK(test(b,w,16,scores)==1);
}
int main(void){
    CHECK(fesetround(FE_TONEAREST)==0&&FLT_RADIX==2&&DBL_MANT_DIG==53);
    CHECK(sizeof(double)==8&&sizeof(uint64_t)==8&&FLT_EVAL_METHOD==0);
    double q=1;
    uint64_t bits;
    memcpy(&bits,&q,8);
    CHECK(bits==UINT64_C(0x3ff0000000000000));
    read_terms();
    controls();
    Box domain={{.866,.866,.125,-.5,-.5,0},{1.5,1.5,.75,.5,.5,.5}};
    logging=1;
    CHECK(feclearexcept(FE_ALL_EXCEPT)==0);
    visit(domain,0);
    CHECK(fetestexcept(FE_DIVBYZERO|FE_INVALID|FE_OVERFLOW)==0);
    write_examples();
    long long sum=0,nlocal=0;
    printf("depth,empty,reduction,local,value,taylor,phase\n");
    for(int k=0;k<=depth;k++){
        printf("%d",k);
        for(int i=0;i<6;i++){sum+=leaves[i][k];printf(",%lld",leaves[i][k]);}
        nlocal+=leaves[2][k];
        printf("\n");
    }
    CHECK(total==2*sum-1&&nlocal>0);
    fprintf(stderr,"covered %lld nodes %lld leaves %lld local %d depth\n",total,sum,nlocal,depth);
    for(int k=0;k<=16;k++)if(orders[k])fprintf(stderr,"order %d %lld\n",k,orders[k]);
    return 0;
}
