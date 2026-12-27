"""Check the shortest asymmetric records in the arrow-of-time manuscript."""
import itertools as it
import numpy as np
from scipy.linalg import expm
from scipy.stats import binomtest
from time_arrow import ring, words, overlap


def signed_test(clips):
    """Independent stationary four-frame binary clips, either orientation."""
    s = {'0010':1, '0011':-1, '0101':1, '1011':1}
    s.update({w[::-1]:-v for w,v in list(s.items())})
    values = []
    for z in clips:
        w = ''.join(map(str, z))
        if len(w) != 4 or not set(w) <= {'0','1'}:
            raise ValueError('Need a four-frame binary word')
        values.append(s.get(w, 0))
    n = values.count(1) + values.count(-1)
    return binomtest(values.count(1), n).pvalue if n else 1.


def binary_checks(G, pi, h):
    z = words(expm(h*G),pi,[0,1,0,1],3)
    w = (z-z.T)[0,0,1,0]
    even = [0,2]
    T = lambda v: expm(v*G)[np.ix_(even,even)]
    t, s = T(h), T(2*h)
    assert abs(pi[even]@(t@s-s@t)@np.ones(2) - w) < 1e-13
    for a, b in zip(['0010','0011','0101','1011'],[1,-1,1,1]):
        assert abs((z-z.T)[tuple(map(int,a))]-w*b) < 1e-13
    assert abs(4*abs(w) - 1 + overlap(z)) < 1e-13
    return w


if __name__ == '__main__':
    q = np.array([1.1,1.1,.16,.16])
    p = .995
    G, pi = ring(q,p)
    D = np.s_[::2,::2]
    A, C = G[D], (G@G)[D]
    coeff = -(2*p-1)/(1/q).sum()*(q[0]-q[2])*(q[1]-q[3])
    assert abs(pi[::2]@(A@C-C@A)@np.ones(2) - coeff) < 1e-13
    print('target and estimates of cubic term', coeff)
    for h in np.logspace(0,-4,5):
        print(h, binary_checks(G,pi,h)/h**3)
    W, rho = ring([1,1,1],.52)
    for extra in [False,True]:
        b=[]
        for n in [1,2,3]:
            z=words(expm(G),pi,[0,1,0,1],n)
            if extra:
                z=np.kron(z,words(expm(W),rho,[0,1,2],n))
            b.append(overlap(z))
        x,y,z=b
        assert y >= x*x-1e-13 and 1-x-y+z < -.012
        print('six' if extra else 'two', *b, 'linear gap',1-x-y+z)
    q=np.array([.31,.84,.69,.22])
    G,pi=ring(q,p)
    z=words(np.eye(4)+G,pi,[0,1,0,2],2)
    coeff=(2*p-1)/(1/q).sum()*(q[2]-q[0])
    assert abs((z-z.T)[1,0,2]-coeff) < 1e-13
    print('three colors',overlap(z.sum(axis=0)),overlap(z),coeff)
    assert signed_test(it.product([0,1],repeat=4))==1
    assert abs(signed_test(['0010']*10) - 2.**-9)<1e-14
