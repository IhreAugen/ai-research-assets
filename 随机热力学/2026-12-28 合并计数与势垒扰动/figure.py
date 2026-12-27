"""Figure 1. Arrows denote the positive count or the direction of drive."""
import csv
from fractions import Fraction
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Circle

ink, teal, rust, grey = '#16364B', '#00796F', '#B34220', '#738694'
plt.rcParams.update({'font.size': 10, 'text.color': ink, 'axes.labelcolor': ink,
                     'axes.edgecolor': grey, 'xtick.color': ink, 'ytick.color': ink,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False})
with open('sweep.csv', encoding='ascii') as f:
    data = list(csv.DictReader(f))
ts = [float(Fraction(d['t'])) for d in data]
ds = [1000*float(Fraction(d['D'])) for d in data]


def network(ax, coords, edges):
    for i, j, style in edges:
        color, width, arrow = {'mark': (teal, 2.6, '-|>'), 'drive': (rust, 1.6, '-|>'),
                               'neutral': (grey, 1.5, '-')}[style]
        ax.add_patch(FancyArrowPatch(coords[i], coords[j], arrowstyle=arrow, color=color,
                                    linewidth=width, mutation_scale=13, shrinkA=10, shrinkB=10))
    for i, pos in enumerate(coords):
        ax.add_patch(Circle(pos, .18, facecolor='white', edgecolor=ink, linewidth=1.3))
        ax.text(*pos, str(i), ha='center', va='center', fontsize=9, weight='bold')
    ax.set(xlim=(-2.05, 2.05), ylim=(-1.65, 1.85), aspect='equal')
    ax.axis('off')


fig, axs = plt.subplots(1, 3, figsize=(10.2, 3.25), gridspec_kw={'width_ratios': [1, 1.2, 1]})
fig.subplots_adjust(left=.018, right=.985, top=.815, bottom=.24, wspace=.27)
ax = axs[0]
network(ax, [(0, 0), (-1.54, .94), (-1.54, -.94), (1.54, .94), (1.54, -.94)],
        [(0, 1, 'mark'), (1, 2, 'drive'), (2, 0, 'drive'),
         (3, 0, 'mark'), (3, 4, 'drive'), (4, 0, 'drive')])
ax.text(-.87, 1.17, r'$3t:t$', ha='center', color=teal)
ax.text(.87, 1.17, r'$1:3$', ha='center', color=teal)
ax.text(0, -1.48, r'$\mathcal{F}_{\rm loop}=3\log 3$ on both loops', ha='center', fontsize=9)
ax = axs[1]
ax.axhline(0, color=grey, lw=.8)
ax.axvline(1, color=grey, lw=.9, linestyle='--')
ax.plot(ts, ds, lw=2.15, color=rust)
ax.scatter([1, 2], [0, ds[39]], s=28, color=teal, zorder=5)
ax.set(xlim=(.05, 8), ylim=(-28, 16), xscale='log', xlabel='Barrier multiplier  $t$',
       ylabel=r'$10^3 D$')
ax.set_xticks([.05, .2, 1, 2, 8], ['0.05', '0.2', '1', '2', '8'])
ax.minorticks_off()
ax.text(1.13, -6.3, 'symmetry', fontsize=9, color=teal)
ax = axs[2]
network(ax, [(0, .4), (.83, -.67), (-.83, -.67), (0, 1.6), (1.8, -1.27),
             (-1.8, -1.27), (-1.02, 1.03)],
        [(0, 1, 'drive'), (1, 2, 'drive'), (2, 0, 'drive'), (0, 3, 'mark'),
         (4, 1, 'mark'), (2, 5, 'mark'), (0, 6, 'neutral'), (6, 3, 'neutral')])
ax.text(.27, 1.04, 'A', color=teal, weight='bold')
ax.text(1.52, -.64, 'B', color=teal, weight='bold')
ax.text(-1.52, -.64, 'C', color=teal, weight='bold')
for x, title in zip([.025, .36, .735], ['(a)  Opposite counts', '(b)  Two-event defect',
                                       '(c)  Three reporters']):
    fig.text(x, .93, title, fontsize=11, weight='bold', va='top')
fig.savefig('events.pdf', metadata={'CreationDate': None, 'ModDate': None})
fig.savefig('events.png', dpi=200)
