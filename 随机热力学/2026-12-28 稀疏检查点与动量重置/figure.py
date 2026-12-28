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
plt.close(fig)

# Relative entropy is for a whole dependent record, not independent lags.
with open('near.csv',encoding='ascii') as f:
    near=list(csv.DictReader(f))
with open('archives.csv',encoding='ascii') as f:
    archives=list(csv.DictReader(f))
fig,(ax,bx)=plt.subplots(1,2,figsize=(9.6,3.9))
fig.subplots_adjust(left=.092,right=.965,top=.848,bottom=.19,wspace=.39)
for tag,color,marker,label in [('fixed',sea,'o',r'$\rho=1/8$'),
                               ('shrinking',ink,'^',r'$\rho=\delta$'),
                               ('zero',red,'s',r'$\rho=0$')]:
    pts=sorted((float(u['delta']),float(u['kl'])) for u in near
               if u['n']=='64' and u['sign']=='1' and u['rho_case']==tag)
    x,y=zip(*pts)
    ax.loglog(x,y,lw=2,marker=marker,color=color,ms=4.5,label=label)
ax.legend(loc='upper left',handlelength=1.6)
ax.set_xticks([1e-9,1e-7,1e-5,1e-3])
ax.set_yticks([1e-40,1e-32,1e-24,1e-16,1e-8])
ax.set(xlabel=r'Detuning  $\delta$  (radians)',ylabel='Relative entropy (nats)',
       xlim=(5e-10,.021),ylim=(2e-41,5e-6))
settings=[('random','Random'),('double_trace','Double alias'),
          ('resonance','Resonant'),('root_boundary','Repeated root'),
          ('short_rank_failure','Rank loss')]
for j,(name,lab) in enumerate(settings):
    pts=[u for u in archives if u['name']==name]
    y=np.array([max(float(v['A_gap']),float(v['Q_gap']),float(v['beta_gap'])) for v in pts])
    q=np.array([np.quantile(y,p) for p in (.5,1)])
    bx.hlines(j,*q,lw=2,color=grey)
    bx.scatter(q,[j,j],color=[sea,red],s=28,zorder=3)
bx.set_xscale('log')
bx.set_yticks(range(5),[lab for _,lab in settings])
bx.invert_yaxis()
bx.set(xlabel='Maximum parameter error per model',xlim=(1e-16,1.45e-10),ylim=(4.6,-1.23))
bx.set_xticks([1e-16,1e-14,1e-12,1e-10])
bx.scatter([],[],color=sea,s=32,label='Median')
bx.scatter([],[],color=red,s=32,label='Largest')
bx.legend(loc='upper center',ncol=2,columnspacing=1.1)
for axis,title in ((ax,'(a)  Near resonance, 64 saved weights'),
                   (bx,'(b)  Recovery from two archives')):
    axis.grid(True,axis='y' if axis==ax else 'x',color='#DCE6E5',lw=.7)
    axis.set_title(title,loc='left',color=ink,fontsize=10.8,weight='bold',pad=11)
fig.savefig('archives.pdf',metadata={'CreationDate':None,'ModDate':None})
fig.savefig('archives.png',dpi=170)
plt.close(fig)
