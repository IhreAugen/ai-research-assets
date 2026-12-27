"""Genus two and three checks. No simulated paths, fitting, or random inputs.

Use the normalization of the double cover y^2=F(z) of the square torus,
F(z)=theta(z-a) theta(z+a) / theta(z)^2, a=1/4. See the paper for
the projection matrix and the distinction between a limiting frame at
integer s and the actual kernel there.
"""
import csv
import json
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre, i0

BASE = Path(__file__).resolve().parent
A = .25
M = 7
FREQ = np.array([1,2,3,4,5,8,9,12,15,16,21,24,31,32,41,48,55,64,79,80,95,96,127,128])
SHIFTS = [0., .23, .5j]
PI = np.pi


def table(name, rows):
    with (BASE/name).open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def th(z, der=0, M=M):
    # theta_1(pi z | i), derivatives with respect to z
    result = 0.
    for i in range(M):
        a = (2*i+1)*PI
        result += 2*(-1)**i*np.exp(-PI*(i+.5)**2)*a**der*np.sin(a*z+der*PI/2)
    return result


def F(z):
    return th(z-A)*th(z+A)/th(z)**2


def b(z,s):
    # w=bar(z) -> w-i contributes exp(-2*pi*s) from the theta ratio.
    return np.exp(2*PI*s*z.imag)*th(z.conjugate()+1j*s)/th(z.conjugate())


def check_form():
    worst = 0.
    for z in [.137+.071j, .38-.11j, -.217+.13j, -.29-.24j]:
        for s in SHIFTS:
            for shift in [1,1j]:
                worst = max(worst,abs(b(z+shift,s)-b(z,s)),abs(F(z+shift)-F(z)))
            # Fourth order finite difference in the interior, independent of the multiplier check.
            h = .00004
            def derivative(k):
                return sum(c*b(z+d*h*k,s) for d,c in [(-2,1),(-1,-8),(1,8),(2,-1)])/(12*h)
            res = (derivative(1)-1j*derivative(1j))/2 + 1j*PI*s*b(z,s)
            worst = max(worst,abs(res))
    assert worst<8e-9
    return worst


def limit(n,s):
    # Integral over one base torus. The cover multiplies this and its limit by two.
    slope = abs(th(0.,1)*th(2*A)/th(A)**2)
    return sum(b(x+0j,s)*np.exp(-2j*PI*n*x) for x in [A,-A])/slope


def sector_nodes(angular, panels, radial=12):
    """Eight Duffy triangles per rectangle. Split radial variable into panels.

    Center the two rectangles at the critical values +a,-a, with side lengths
    1/2,1. Each corner is opposite the center of one pair of triangles.
    The singularity of |F|^{-1} at the center cancels the Jacobian.
    """
    x,w=roots_legendre(radial)
    r=(((x+1)/2)[None,:]+np.arange(panels)[:,None]).ravel()/panels
    wr=np.tile(w/(2*panels),panels)
    x,w=roots_legendre(angular)
    u=(x+1)/2
    wu=w/2
    for center in [A,-A]:
        for sx in [-1,1]:
            for sy in [-1,1]:
                for tri in [0,1]:
                    if tri==0:
                        z=center+r[:,None]*(sx*.25+1j*sy*.5*u[None,:])
                    else:
                        z=center+r[:,None]*(sx*.25*u[None,:]+1j*sy*.5)
                    weight=(wr*r*.125)[:,None]*wu[None,:]
                    yield tri,z,weight


def coefficients(angular,panels,radial):
    total = np.zeros((len(FREQ),len(SHIFTS)),complex)
    area = 0.
    for tri,z,weight in sector_nodes(angular,panels,radial):
        freq=FREQ[:,None]
        w = weight/np.abs(F(z))
        area += weight.sum()
        vals=np.stack([b(z,s)*w for s in SHIFTS],axis=-1)
        if tri==0:
            total += np.exp(-2j*PI*freq*z[:,0].real) @ vals.sum(axis=1)
        else:
            total += np.exp(-2j*PI*freq*z.real.ravel()[None,:]) @ vals.reshape(-1,len(SHIFTS))
    assert abs(area-1)<5e-13
    return total*FREQ[:,None]


def variance():
    rows = []
    # Independent minimization on the one-dimensional Fourier subspace.
    # The exact weighted harmonic representative lies in its closure.
    for t in np.r_[0,2.**(-np.arange(10,0,-1,dtype=float)),np.linspace(.55,2.5,40)]:
        x=np.arange(512)/512
        h=np.sin(2*PI*x)
        z=np.exp(-t*h)
        freq = 2*PI*x[:,None]*np.arange(1,21)[None,:]
        D=np.column_stack([np.cos(freq),np.sin(freq)])
        mat=D.T@(D*z[:,None])/len(x)
        rhs=-D.T@z/len(x)
        c=np.linalg.solve(mat,rhs)
        Bx=np.mean(z*(1+D@c)**2)
        By=z.mean()
        R=By/Bx
        assert abs(R-i0(t)**2)<2e-12
        e=2*np.mean((t*2*PI*np.cos(2*PI*x))**2)
        assert abs(e-4*PI**2*t*t)<5e-12
        rows.append(dict(t=t,ratio=R,exact=i0(t)**2,energy_integral=e,
                         ratio_second_coefficient=(R-1)/t**2 if t else .5,
                         ratio_error=abs(R-i0(t)**2)))
    return rows


def quartic_checks():
    """Exact complex rational arithmetic for the genus-three sections.

    x runs through the roots of a monic quartic. Test the bilinear
    residue identity, and the real rank of the Hermitian equations.
    """
    from fractions import Fraction as Rat
    from itertools import permutations
    from math import prod

    def mul(v,w):
        a,b=v
        c,d=w
        return a*c-b*d, a*d+b*c

    def inv(v):
        a,b=v
        return (a/(a*a+b*b),-b/(a*a+b*b))

    def det(mat):
        return sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
                   *prod(mat[i][p[i]] for i in range(4)) for p in permutations(range(4)))

    def complex_sum(words):
        return tuple(sum(v[i] for v in words) for i in (0,1))

    results = []
    for s in [Rat(-2),Rat(-1,1000),Rat(0),Rat(1,1000),Rat(1,10),Rat(1),Rat(2)]:
        xs = [(Rat(j),s if j==2 else Rat(0)) for j in [-1,0,1,2]]
        weights = []
        for x,y in xs:
            slope = (Rat(1),Rat(0))
            for a,b0 in xs:
                if (x,y)!=(a,b0):
                    slope = mul(slope,(x-a,y-b0))
            weights.append(inv(slope))
        for _ in range(3):
            assert complex_sum(weights)==(0,0)
            weights = [mul(w,t) for w,t in zip(weights,xs)]
        H = [[1,x,y,x*x+y*y] for x,y in xs]
        # The minor from rows 0,1,2 and columns 0,1,3 is always nonzero.
        assert [x[3] for x in H[:3]]==[1,0,1]
        value=det(H)
        assert abs(value)==2*abs(s)
        results.append(dict(s=str(s),det=str(value),rank=4 if value else 3,
                            bilinear_residues_zero=True))
    return results


def local_kernel_checks():
    """Scalar Cauchy kernel on the plane, b=-conj(x)*exp(-|x|^2), a=-exp(-|y|^2)/4.

    Compare polar integration of the original kernel after angular averaging
    with Cartesian quadrature in m=(x+y)/2 and u=x-y. In both cases the
    odd angular contribution proportional to conj(m)/conj(u) is zero.
    """
    from scipy.special import j0, roots_hermite
    tests = []
    for n in (0,.5,1,2,4,8,16):
        target = PI/(8*(1+n*n))
        # Integrate radii X=sqrt(2)|m|, Y=|u|/sqrt(2) with argument 2nXY.
        deg = int(100+36*n)
        x,weights = roots_legendre(deg)
        x = 4*(x+1)
        weights = 4*weights*x*np.exp(-x*x)
        polar = (PI/2)*(weights @ j0(2*n*x[:,None]*x[None,:]) @ weights)
        # Factor the four-dimensional Gaussian into two real 2D factors.
        # Integrate out the difference coordinate by its Gaussian transform.
        h,w = roots_hermite(int(112*(1+n*n)))
        cartesian = np.dot(w,np.exp(-(n*h)**2))**2/8
        assert abs(polar-target)<3e-13 and abs(cartesian-target)<3e-13
        tests.append(dict(n=n,polar_degree=deg,cartesian_degree=len(h),formula=target,
                          polar=float(polar),cartesian=float(cartesian),
                          scaled=float(n*n*polar)))
    return tests


def two_disk_checks():
    """Test the sign and normalization of the mixed derivative in Section 8.3.

    Integrate the undifferentiated planar cross kernel twice in its moving
    poles (counterclockwise contours divided by 2*pi*i). Use unit-mass,
    radial densities on separate disks. The double residue and the disk
    mean-value identity give 8/pi/(p-q)^4. This is a kernel check, without
    any assumption that these artificial inputs are real surface data.
    """
    def circle(m):
        return np.exp(2j*PI*np.arange(m)/m)

    def disk(center,radius,n):
        s,w=roots_legendre(n)
        s=(1+s)/2
        w=(w/2)*3*(1-s)**2
        z=center+radius*np.outer(np.sqrt(s),circle(3*n))
        return z.ravel(), np.repeat(w/(3*n),3*n)

    def quadrature(p,q,n,m):
        length=abs(p-q)
        x,wx=disk(p,.07*length,n)
        t,wt=disk(q,.09*length,n)

        def contour(center,radius):
            dz=radius*circle(m)
            z=center+dz
            # Integral of da/((x-a)(t-a)) divided by 2*pi*i.
            return ((dz/m)/(x[:,None]-z)) @ (1/(t[None,:]-z[:,None]))

        ia=contour(p,.24*length)
        ib=contour(q,.29*length)
        return (-8/PI)*(wx @ ((ia*ib)/(x[:,None]-t)**2) @ wt)

    tests=[]
    for p,q in [(-1,1),(-.2+.3j,.5+.8j),(1.3j,-.7),(.36-.27j,-.2+.1j)]:
        exact=8/PI/(p-q)**4
        values=[quadrature(p,q,n,m) for n,m in [(6,32),(10,64)]]
        err=max(abs(v-exact) for v in values)
        assert err<5e-12*abs(exact)
        tests.append(dict(p=str(p),q=str(q),theory=str(exact),
                          rule="(radial,angular,contour)=(6,18,32) and (10,30,64)",
                          coarse=str(complex(values[0])),fine=str(complex(values[1])),
                          relative_error_max=float(err/abs(exact))))
    return tests


def main():
    error = check_form()
    reference = coefficients(160,16,14)
    repeat = coefficients(144,14,12)
    rows=[]
    for k,n in enumerate(FREQ):
        for j,s in enumerate(SHIFTS):
            v=reference[k,j]
            pred=limit(int(n),s)
            rows.append(dict(n=n,s=s,real=v.real,imag=v.imag,modulus=abs(v),
                             limit_real=pred.real,limit_imag=pred.imag,limit_modulus=abs(pred),
                             asymptotic_error=abs(v-pred),refinement_gap=abs(v-repeat[k,j])))
    var=variance()
    gap = max(row["refinement_gap"] for row in rows)
    last = max(row["asymptotic_error"] for row in rows if row["n"]>=95)
    assert gap<2e-7, gap
    assert last<.01, last
    assert all(abs(limit(n,0))<1e-12 for n in FREQ if n%2==1)
    assert all(abs(limit(n,.23))>.01 for n in FREQ)
    assert all(abs(limit(n,.5j))<1e-12 for n in FREQ if n%2==0)
    table("projection.csv",rows)
    table("variance.csv",var)
    quartics = quartic_checks()
    info = dict(phase="theta=2 pi Re(z)",critical_values=[-.25,.25],
                theta_terms=M,frequencies=FREQ.tolist(),offsets=[str(s) for s in SHIFTS],
                tests=len(rows),genus=2,form_residual=float(error),
                quadrature="Duffy, (angular, radial panels, order) = (160,16,14) vs (144,14,12)",
                max_refinement_gap=float(gap),max_asymptotic_error_n_ge_95=float(last),
                variance_checks=len(var),max_variance_ratio_error=float(max(x["ratio_error"] for x in var)),
                expected_limit={"s=0, n odd":0,"s=0.5j, n even":0},
                genus_three_quartic_sections_exact=quartics,
                local_kernel=local_kernel_checks(),
                cross_kernel=two_disk_checks(),
                note="Exact quartic rank tests. Numerical genus-two comparisons. No theorem uses quadrature.")
    (BASE/"checks.json").write_text(json.dumps(info,indent=2)+"\n",encoding="utf8",newline="\n")
    print(gap,last,error,info["max_variance_ratio_error"])
    for row in rows[-6:]:
        print(row)


if __name__=="__main__":
    main()
