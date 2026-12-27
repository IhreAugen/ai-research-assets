"""High-cutoff repeat of bolza.py. Set aside memory for the quadrature matrices."""
from bolza import *
if __name__=='__main__':
    d,Z,v=kz_values(208,241)
    print('KZ at L=208',d[-1],'normalization',Z)
    rows,s=convergence(88,112,(80,88))
    print('T=0.06',rows[-5])
    print('gain limits',[(t,(normalized(s,0.,88,[t])[0]-normalized(s,t/6,88,[t])[0])/t**2) for t in [1.e-3,1.e-4,1.e-5]])
