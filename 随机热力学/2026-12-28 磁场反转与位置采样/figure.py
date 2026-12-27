"""Plot the deterministic matrix-exponential and information calculations."""
import csv
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator
import numpy as np

ink, sea, red, gray, gold = '#18354D', '#00776C', '#B44325', '#738694', '#AF7910'
plt.rcParams.update({'font.size': 10.5, 'text.color': ink, 'axes.labelcolor': ink,
                     'axes.edgecolor': gray, 'xtick.color': ink, 'ytick.color': ink,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False,
                     'legend.frameon': False, 'legend.fontsize': 9.2})


def rows(name, **params):
    with open(name, encoding='ascii') as f:
        out = [{k: float(v) if k != 'noise' else v for k, v in r.items()}
               for r in csv.DictReader(f)]
    selected = [r for r in out if all(r[k] == v for k, v in params.items())]
    assert selected
    return {k: np.array([r[k] for r in selected]) for k in selected[0]}


fig, axs = plt.subplots(2, 2, figsize=(9.1, 6.6))
fig.subplots_adjust(left=.104, right=.98, top=.93, bottom=.093, hspace=.52, wspace=.30)
for ax, title in zip(axs.flat, ['(a)  A positive drive can look negative',
                                '(b)  Response removes the field offset',
                                '(c)  Resolving a whole-turn alias',
                                '(d)  Information from five frames per field']):
    ax.set_title(title, loc='left', color=ink, weight='bold', fontsize=10.7, pad=9)
    ax.grid(True, axis='y', color='#DDE4E5', linewidth=.65)
for sgn, label, color in ((1., r'$+B$',red), (-1., r'$-B$',sea)):
    d = rows('crossover.csv', m=1e-6, omega=.8, b=sgn)
    l = d['lam']
    axs[0,0].semilogx(l, d['raw'], color=color, lw=2.4, label=label)
    axs[0,1].semilogx(l, d['corrected']/d['s'], color=color, lw=2.3,
                      ls='--' if sgn < 0 else '-', label=label+r', $\omega=0.8$')
    z = rows('crossover.csv', m=1e-6, omega=0., b=sgn)
    axs[0,1].semilogx(l, z['corrected']/z['s'], color=gray, lw=2.,
                      label='equilibrium' if sgn > 0 else None)
axs[0,0].axhline(0, color=ink, lw=.8)
axs[0,0].set_ylabel('Raw area per time')
axs[0,0].legend(loc='upper left', ncol=2)
axs[0,1].set_ylabel('Corrected area / variance')
axs[0,1].set_ylim(-.09,1.01)
axs[0,1].legend(loc='center left')
for ax in axs[0]:
    ax.set_xlabel(r'Frame interval / relaxation time  $\lambda$')
    ax.set_xlim(l.min(), l.max())
d = rows('aliases.csv', b=1.+2*np.pi)
ax=axs[1,0]
ax.semilogx(d['m'], d['field_est'], color=sea, lw=2.2, label='joint amplitude and phase')
ax.semilogx(d['m'], d['wrapped_est'], color=red, lw=2.2, label='wrapped phase only')
ax.axhline(1.+2*np.pi, color=ink, lw=1., ls='--', label=r'true $b=1+2\pi$')
ax.set(xlabel='Inertial time  $m$', ylabel='Inferred field', ylim=(-.55,9))
ax.legend(loc='center left')
ax=axs[1,1]
for noise, label, color in [('0.1', r'$\ell=0.1$',red), ('0.3',r'$\ell=0.3$',gold),
                            ('sqrt(m)',r'$\ell=\sqrt{m}$',sea)]:
    d = rows('information.csv', noise=noise)
    ax.loglog(d['m'],d['kl'], color=color, lw=2.1, label=label)
ax.set(xlabel='Inertial time  $m$', ylabel='Relative entropy (nats)')
ax.yaxis.set_major_locator(LogLocator(base=10,numticks=5))
ax.legend(loc='lower right')
for ax in axs[1]:
    ax.set_xlim(1e-7,1e-2)
fig.savefig('sampling.pdf', metadata={'CreationDate':None,'ModDate':None})
fig.savefig('sampling.png', dpi=170)
