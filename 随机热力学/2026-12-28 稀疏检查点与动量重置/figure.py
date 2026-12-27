"""Rebuild the checkpoint and paired-reset illustrations from saved data."""
from fractions import Fraction as F
import csv
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

ink, sea, red, grey = '#16364B', '#00776B', '#B44220', '#788B99'
plt.rcParams.update({'font.size': 10, 'text.color': ink, 'axes.labelcolor': ink,
                     'axes.edgecolor': grey, 'xtick.color': ink, 'ytick.color': ink,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False,
                     'legend.frameon': False, 'legend.fontsize': 9})


def series(name):
    with open(name, encoding='ascii') as f:
        rows = list(csv.DictReader(f))
    return {key: np.array([float(F(row[key])) for row in rows]) for key in rows[0]}


fig, (ax, bx) = plt.subplots(1, 2, figsize=(9.35, 3.45))
fig.subplots_adjust(left=.083, right=.979, top=.84, bottom=.185, wspace=.33)
data = series('lags.csv')
step = np.arange(13)
for x in (0, 6, 12):
    ax.axvspan(x-.28, x+.28, color='#D7EFEA', lw=0)
ax.axhline(0, lw=.8, color=grey)
ax.plot(step, data['arrow'][step], marker='o', markersize=4, color=red, lw=1.8,
        label='Momentum')
ax.plot(step, np.zeros(13), '--', color=ink, lw=1.6, label='Memoryless')
ax.scatter([0, 6, 12], [0, 0, 0], s=42, zorder=5, edgecolor=sea, facecolor='white',
           linewidth=1.8, label='Saved every 6 steps')
ax.legend(loc='upper right')
ax.set(title='', ylabel=r'$C_{12}(k)-C_{21}(k)$', xlabel='Update lag  $k$',
       xlim=(-.4,12.4), ylim=(-.106,.37))
ax.set_xticks(np.arange(0,13,2))
m = series('simulation.csv')
x = m['delay']
bx.bar(x, m['exact'], color=sea, width=.55, label='Exact second moment', zorder=2)
bx.errorbar(x, m['simulated'], 2*m['se'], fmt='o', color=red, ms=4, lw=1.4, capsize=4,
            label=r'Mean $\pm$ 2 standard errors', zorder=3)
bx.set_xticks(x)
bx.set(xlabel='Updates from reset to saved weight', ylabel='Mean squared weight difference',
       ylim=(-.016,.29))
for xi, y, txt in zip(x, m['exact'], ['1/4','1/16','0','1/256','1/1024','0']):
    bx.text(xi, y+.012, txt, color=ink, ha='center', size=9)
bx.legend(loc='upper right')
bx.grid(True, axis='y', color='#E3E9ED')
for axis, title in ((ax,'(a)  Saving every sixth step erases the arrow'),
                    (bx,'(b)  A reset can also be invisible')):
    axis.set_title(title, loc='left', color=ink, fontsize=10.4, weight='bold', pad=12)
fig.savefig('reset.pdf', metadata={'CreationDate':None, 'ModDate':None})
fig.savefig('reset.png', dpi=175)
