"""Figures 1 and 2. Inputs are exact sweep and delay tables."""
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
plt.close(fig)

# Figure 2. Direction access, late failure and the magnitude of the first gap.
with open('delay.csv',encoding='ascii') as f:
    delay=list(csv.DictReader(f))
fig=plt.figure(figsize=(10.2,3.28))
left=fig.add_axes([.012,.095,.30,.72])
mid=fig.add_axes([.398,.225,.225,.58])
right=fig.add_axes([.75,.225,.226,.58])
for x,title in zip([.022,.345,.685],['(a)  The three branch tests',
                                    '(b)  First failed count',
                                    '(c)  Detectable gap']):
    fig.text(x,.955,title,weight='bold',fontsize=11,va='top')
coords=[(-1.44,.91),(1.45,.91),(-1.44,.03),(1.45,.03),
        (-1.44,-.85),(1.45,-.85),(0,-1.41)]
for u,v,sty in [(0,1,'mark'),(3,2,'mark'),(4,5,'mark'),(4,6,'neutral'),(5,6,'neutral')]:
    col=teal if sty=='mark' else grey
    left.add_patch(FancyArrowPatch(coords[u],coords[v],arrowstyle='-|>' if sty=='mark' else '-',
                                  linewidth=2.3 if sty=='mark' else 1.5,shrinkA=9,shrinkB=9,
                                  mutation_scale=12,color=col))
for i,pos in enumerate(coords):
    left.add_patch(Circle(pos,.14,facecolor=ink if i in (0,2,4) else 'white',
                          edgecolor=ink,linewidth=1.2))
for y,txt in [(.91,'+'),(.03,'−'),(-.85,'+, 0')]:
    left.text(0,y+.09,txt,ha='center',va='bottom',weight='bold',color=teal)
for i in [0,2,4]:
    left.text(-1.72,coords[i][1],str(1+i//2),va='center',ha='right')
left.text(0,-1.93,'Filled nodes attach to the core',ha='center',va='bottom',fontsize=8.7)
left.set(xlim=(-1.97,1.94),ylim=(-2.03,1.5),aspect='equal')
left.axis('off')
for setting,mark,col in [('0','o',teal),('1','s',rust)]:
    rows=[r for r in delay if r['setting']==setting]
    xs=[int(r['L']) for r in rows]
    ys=[abs(float(Fraction(r['gap3']))) for r in rows]
    if setting=='0':
        mid.plot(xs,[int(r['incident_vertices'])-1 for r in rows],color=grey,
                 ls='--',lw=1.6,label=r'Cutoff $m_0-1$')
        mid.plot(xs,[int(r['first_failure']) for r in rows],'o-',ms=4.1,lw=1.6,
                 color=teal,label=r'First $2L+1$')
    right.plot(xs,ys,marker=mark,lw=1.55,ms=4,color=col,
               label='Uniform paths' if setting=='0' else 'Varied barriers')
for ax in [mid,right]:
    ax.set(xlim=(1.68,10.35),xticks=[2,4,6,8,10],xlabel=r'Path length $L$')
    ax.set_axisbelow(True)
    ax.grid(axis='y',color='#DDE5E7',lw=.7)
mid.set(ylabel='Number of reports',ylim=(3,27),yticks=[5,10,15,20,25])
mid.legend(loc='upper left',fontsize=8.2,frameon=True,facecolor='white',edgecolor='none',
           framealpha=1,handlelength=1.5,borderpad=.12)
right.set(yscale='log',ylabel=r'$|p_{2L+1}(3)-p_{2L+1}(-3)|$',ylim=(5e-10,.001))
right.set_yticks([1e-9,1e-7,1e-5,1e-3])
right.legend(loc='lower left',fontsize=8,frameon=True,facecolor='white',edgecolor='none',
             framealpha=1,handlelength=1.25,borderpad=.12)
fig.savefig('delays.pdf',metadata={'CreationDate':None,'ModDate':None})
fig.savefig('delays.png',dpi=200)
