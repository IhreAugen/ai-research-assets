"""Independent symbolic checks of scalar costs, derivatives and rate placement."""
import sympy as sp
from exact import dump


def run():
    x,r,s,b,z,c,u,v,y,h,m,t=sp.symbols("x r s b z c u v y h m t",positive=True)
    checks={}
    def check(tag,exp):
        val=sp.factor(exp)
        assert val==0,(tag,val)
        checks[tag]=str(val)
    def cost(A,P):
        D=(A*P+P*A.T)/2
        J=(A*P-P*A.T)/2
        return (P.inv()*J.T*D.inv()*J).trace()
    I=sp.eye(3)
    A=sp.Matrix([[1,2*sp.sqrt(r),0],[0,1,-1],[0,1,1]])
    P=sp.diag(1,1,x)
    D=(A*P+P*A.T)/2
    den=(6-4*r)*x-x*x-1
    check("oscillator determinant",4*D.det()-den)
    check("oscillator transform",(I-(1+s)*(s*I+A).inv()*D)[0,0]/2-r*(s+1)/(s*s+2*s+2))
    F=2*((1-2*r)*x**2+(4*r+2)*x+1)/den
    check("oscillator cost",cost(A,P)-F)
    quad=(2*r*r-3*r+2)*x**2+r*x-2
    check("oscillator derivative",sp.diff(F,x)-8*quad/den**2)
    check("optimal variance",quad.subs(x,4/(r+sp.sqrt(17*r*r-24*r+16))))
    U=z*(1+b)*(s+b)/(b-z*(s+b))
    eq=(1-z)*b**2-2*s*z*b-s*(1+s*z)
    check("single derivative",sp.diff(U,b)-z*eq/(b-z*(s+b))**2)
    opt=(z*sp.sqrt(s)+sp.sqrt(1+(s-1)*z))/(1-z)
    check("single optimal rate",eq.subs(b,sp.sqrt(s)*opt))
    check("single cost",U.subs(b,sp.sqrt(s)*opt)-opt**2+1)
    # h here denotes the coupling mass, m the squared rotational strength.
    A=sp.Matrix([[1,2*sp.sqrt(h),0],[0,b,sp.sqrt(m)],[0,-sp.sqrt(m),c]])
    check("equal pair cost",cost(A,I)-m*(b+c)/(b*c)-(1+b+m/b)*h/(b-h))
    check("equal pair data",(s+b+m/(s+c)-t-b-m/(t+c)).subs(m,(s+c)*(t+c)))
    gap=(y-u)*(v-y)/(u*v*(1+y*y))
    line=y*(1-1/(u*v))+1/u+1/v
    check("chord",line/(y+1/y)-1-gap)
    h0=(u+v)*(1-y*y)+2*(u*v-1)*y
    check("center derivative",sp.diff(gap,y)*u*v*(1+y*y)**2-h0)
    check("optimal center",h0.subs(y,(u*v-1+sp.sqrt((1+u*u)*(1+v*v)))/(u+v)))
    a=1+sp.sqrt(2)
    check("unbounded span",(a-1)/(2*(1+a*a)+a-1)-(4*sp.sqrt(2)-5)/7)
    assert len(checks)==14
    dump("identities",dict(sympy=sp.__version__,residuals=checks))
    return len(checks)


if __name__=="__main__":
    print(run())
