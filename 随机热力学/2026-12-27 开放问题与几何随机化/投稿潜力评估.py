"""Produce the four-page reading guide. Requires ReportLab, PyMuPDF and Microsoft YaHei.
Pass a font folder with msyh.ttc and msyhbd.ttc if fonts are not on the default path.
"""
import os
import re
import sys
from pathlib import Path
from urllib.parse import quote
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader
import pymupdf
from reportlab import rl_config
rl_config.useA85=0

ROOT=Path(__file__).resolve().parent
FONTS=Path(sys.argv[1]) if len(sys.argv)>1 else Path(os.environ['WINDIR'])/'Fonts'
for label,name in [('Text','msyh.ttc'),('Bold','msyhbd.ttc')]:
    fm.registerFont(TTFont(label,str(FONTS/name)))
W,H=595,842
L,R=43,552
width=R-L
out=ROOT/'投稿潜力评估.pdf'
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('随机热力学研究稿的投稿潜力评估')
c.setSubject('09 号与 21 号的物理贡献、证明风险和其他稿件的优先次序')
c.setAuthor('AI 研究资产')
ink='#142F43'
body='#213B49'
dim='#4D6470'
teal='#006D70'
rust='#A63E1F'
faint='#E9F4F2'
rule='#CAD9DC'
paper='#FFFFFF'
light='#F2F5F6'
prefix='https://github.com/ZerooVector/ai-research-assets/blob/main/'
def localpath(n,file):
    return next(ROOT.glob(f'{n:02d} *'))/file
def href(n,file):
    path=localpath(n,file) if n else ROOT/file
    assert path.is_file(),path
    return prefix+quote(path.relative_to(ROOT.parent.parent).as_posix(),safe='/')
full=href(0,'投稿潜力评估.md')
def text(x,y,s,sz=10,color=body,bold=False,align='l',url=None):
    font='Bold' if bold else 'Text'
    unsupported=[ch for ch in s if ord(ch) not in fm.getFont(font).face.charToGlyph]
    assert not unsupported,unsupported
    a=fm.stringWidth(s,font,sz)
    if align=='r':x-=a
    if align=='c':x-=a/2
    assert x>=12 and x+a<=W-12,(x,a,s)
    c.setFillColor(HexColor(color))
    c.setFont(font,sz)
    c.drawString(x,H-y,s)
    if url:
        c.linkURL(url,(x,H-y-3,x+a,H-y+sz),relative=0,thickness=0)
    return a
def line(x,y,x1,y1,color=rule,w=.65):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
    c.line(x,H-y,x1,H-y1)
def box(x,y,w,h,fill):
    c.setFillColor(HexColor(fill))
    c.rect(x,H-y-h,w,h,stroke=0,fill=1)
def para(x,y,s,w=width,sz=10.6,leading=18.5,color=body,bold=False):
    font='Bold' if bold else 'Text'
    cur=''
    for t in re.findall(r"[a-zA-Z0-9.α-ω%/−√+²=]+|.",s):
        if fm.stringWidth(cur+t,font,sz)>w and cur:
            if t in '。！），、》”」？％' or cur[-1] in '《（“「':
                k=-1
                while len(cur)+k>0 and cur[k-1] in '0123456789.':k-=1
                cur,t=cur[:k],cur[k:]+t
            text(x,y,cur,sz,color,bold)
            y+=leading
            cur=''
        cur=(cur+t).lstrip()
    if cur:
        text(x,y,cur,sz,color,bold)
        y+=leading
    return y
def tag(y,title):
    box(L,y-10,3,11,teal)
    text(L+10,y,title,12.6,ink,True)
def links(y,arr):
    x=L
    for label,url in arr:
        dx=text(x,y,label,9,teal,True,url=url)
        line(x,y+3,x+dx,y+3,'#76AAA6',.45)
        x+=dx+18
    assert x-18<=R+1
def page(i,topic,title,kicker):
    c.bookmarkPage('page'+str(i))
    c.addOutlineEntry(title,'page'+str(i))
    text(L,39,'随机热力学    /    投稿潜力评估',9,teal,True)
    text(R,39,'2026.12.28     /     '+topic,8.8,dim,False,'r')
    line(L,52,R,52,ink,1)
    text(L,92,title,23,ink,True)
    text(L,117,kicker,10.7,dim)
    line(L,786,R,786)
    text(L,805,'AI 研究资产    /    研究稿尚未经过同行评议',8.5,dim)
    text(R-57,805,'查看完整评估与文献',8.5,teal,True,'r',url=full)
    text(R,805,'0'+str(i)+'   /   04',9,ink,True,'r')
def done():
    c.showPage()
page(1,'投稿次序','先送哪几篇给专家读','如果只有两次完整审读机会，我会分给 09 和 21。若另备一篇专业长文，先做 06。')
box(L,143,width,99,faint)
text(L+15,168,'两篇值得按 Physical Review Letters 的标准准备',13.1,teal,True)
para(L+15,192,'09 的物理反例最容易讲清。21 的普适界最符合形式化理论的偏好。两篇都有直接先例，也都有可检验的新判断。物理组会先讲 09，算子与随机过程讨论班先讲 21。',width-30,10.6,17.3)
text(L,272,'编号',9,dim,True)
text(L+44,272,'先看这项贡献',9,dim,True)
text(L+375,272,'建议路线',9,dim,True)
line(L,282,R,282,ink,.8)
def row(y,n,title,subtitle,venue,risk,file):
    text(L,y+4,f'{n:02d}',17,teal,True,url=href(n,file))
    text(L+44,y,title,11.4,ink,True,url=href(n,file))
    text(L+44,y+19,subtitle,9.3,dim)
    text(L+375,y,venue,10.2,teal,True)
    text(L+375,y+19,risk,9.35,dim)
    line(L,y+34,R,y+34)
row(306,9,'耗散单阱能伪装成平衡双阱','整段位置录像同分布。施加位移后，一边衰减，一边放大。','优先冲 PRL','先检验调参误差','invisible.pdf')
row(365,21,'电流计时与方向判别的完整可达区间','固定耗散与计时精度，误判曲线的面积还能相差多少？','优先冲 PRL','分开审主界与可达性','current_clocks.pdf')
row(424,6,'计时增益能排除小网络','观测一条边，罕见反转的速度限制相容的网络规模。','优先 PRE 长文','量化稀有样本的代价','timing.pdf')
row(483,3,'录像完全可逆，却能证明系统耗散','完整单时滞转移核给出相容扩散及最低耗散。','PRResearch 或 PRE','先审非自伴谱反演','stroboscopic.pdf')
row(542,14,'方向判断达到 99% 的耗散门槛','在稿件假设下需要约 10.82 个玻尔兹曼常数的平均熵产生。','PRE，保留短稿机会','厘清与 16、21 的重叠','arrow_of_time.pdf')
tag(612,'如何理解这份排序')
end=para(L,637,'排序同时看物理意义、与最接近文献的距离、关键证明能否独立重建，以及给实验的预言是否真的可量。PRL 最看重能够改变领域判断的进展。需要完整分类、边界证明和误差分析的结果，PRE 更有展开空间。',width,10.6,18.5)
para(L,end+8,'目前没有一篇适合原样署名送刊。人类作者仍需复核关键推导与文献，记录并披露用于研究、起稿和作图的实质性 AI 辅助。点击表内的编号或题目可读英文稿。',width,10.5,18,dim)
links(756,[('PRL 选稿标准','https://journals.aps.org/prl/about'),('PRE 期刊范围','https://journals.aps.org/pre/about'),('PRResearch 期刊范围','https://journals.aps.org/prresearch/about'),('APS 的 AI 使用要求','https://journals.aps.org/authors/appropriate-use-ai-tools')])
done()
page(2,'09   /   隐藏活性','录像里有两个阱，装置里可能只有一个','物理亮点在于主动干预能区分两种被动观测完全相同的动力学。')
y=para(L,153,'一颗粒子在单势阱里运动，背后有个随机改变推力方向的马达。另一颗粒子在双势阱里做平衡热运动。调好翻转率以后，两台装置的全部稳态位置轨迹同分布。连峰间等待时间也一样。只有前者在持续放热。')
im=ImageReader(str(localpath(9,'有限位移检验/pulse.png')))
iw,ih=im.getSize()
height=width*ih/iw
c.drawImage(im,L,H-213-height,width,height,mask='auto')
text(L,419,'图中只改变粒子位置，保留原来的马达状态。灰带为筛选起点的范围，虚线标出读数时刻。',9,dim)
box(L,442,width,89,light)
for dx,val,title,color in [(14,'0.930','单阱的平均响应',rust),(182,'1.045','双阱的平均响应',teal),(350,'1.000','初始偏移恰好保留',ink)]:
    text(L+dx,480,val,22,color,True)
    text(L+dx,506,title,10.2,body)
tag(562,'这个差别有解析保证')
y=para(L,585,'选定无量纲曲率和观测时长均为 1/4。只接纳离中心不超过 1/4 的起点，给粒子不超过 1/4 的非零位移。两组的平均位置差除以初始位移，单阱严格小于 0.940，双阱严格大于 1.026。上图是分别求解两个生成元得到的数值。')
tag(657,'最可能被审稿人追问的地方')
y=para(L,680,'反例针对 Knight 与 Pruessner 预印本第 III 节的唯一性讨论，保留其谐势计算。匹配条件要说清楚。只有约 7.38% 的稳态起点入选，有限宽度的脉冲、观测噪声和制备成本仍需检验。')
links(756,[('二态主稿',href(9,'invisible.pdf')),('两页有限位移证明',href(9,'有限位移检验/finite_pulse.pdf')),('中文推导及数据',href(9,'有限位移检验/README.md')),('对照文献第 III 节','https://arxiv.org/pdf/2605.29201v2#page=8')])
done()
page(3,'21   /   电流计时','两只一样准的钟，能否同样快地看出倒放','形式化理论中，最值得检验的是两种观测如何由同一套算符控制。')
y=para(L,151,'第一位观察者给每次跳跃赋权，反向跳就扣回同样的数，用净电流猜录像时长。第二位观察者知道时长，要从完整路径分辨正放和倒放。两者对随机等待的敏感程度不同。')
box(L,207,width,110,faint)
text(L+15,233,'扣除共同的耗散基准后，两种代价的关系',11,teal,True)
text(W/2,270,'(2√3 − 3)(P − 2/σ)   ≤   τ − 2/σ   ≤   P − 2/σ',16.7,ink,True,'c')
text(L+15,297,'P 是校准后最优电流的长期方差率，τ 是两倍最优误判率对时长的积分。σ 为熵产生率。',9.35,dim)
tag(352,'例子    固定 σP = 4，误判面积还能相差多少')
a,b=L+116,R-22
xx=lambda v:a+(b-a)*(v-2)/2
for x0,desc in [(2,'2.000'),(4*3**.5-4,'2.928…'),(4,'4.000')]:
    x=xx(x0)
    line(x,388,x,473,rule,.65)
    text(x,384,desc,9.4,dim,False,'c')
text(L,384,'单位    στ',9.3,dim)
for i,(label,color) in enumerate([('光滑环面扩散',teal),('六态跳链',rust)]):
    y0=412+43*i
    text(L,y0+4,label,10.3,ink,True)
    line(a,y0,b,y0,rule,1)
    lo=xx(4*3**.5-4)
    line(lo,y0,b,y0,color,3.3)
    for j,x in enumerate((lo,b)):
        c.setFillColor(HexColor(paper if i==1 and j==0 else color))
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(1.8)
        c.circle(x,H-y0,4.2,stroke=1,fill=1)
para(L,495,'实心端点可取到。空心端点可任意逼近，不能用有限双向跳率取到。六个状态足以实现其余每个值，是否能用更少的状态仍需另证。',width,9.7,16.4,dim)
tag(558,'从长时定理回到有限录像')
para(L,582,'独立抽取指数分布的录像时长。在正放样本中，若一种反对称电流与时长的相关系数达到 0.9，那么知道片长并看到完整路径的最佳判断者，平均误判率至多 9.5%。这一保证仅针对最优判别。')
tag(653,'怎样判断它够不够一篇短文')
para(L,676,'已知的最优电流、负熵占时和计时不确定关系各有先例。最有分量的是这三者之间带锐常数的双向界。分开检查算符比较和端点构造。主界假设稳态、时间反演下的偶变量、完整路径和正反等先验。')
links(756,[('四页主文',href(21,'current_clocks.pdf')),('算符证明',href(21,'current_proofs.pdf')),('区间构造',href(21,'supplement_sharp.pdf')),('文献对照',href(21,'选题核查.md')),('已有的计时优化','https://doi.org/10.1103/rpls-mp8z')])
done()
page(4,'后续选择   /   复核风险','再看四个物理问题和一道几何题','优先保留能独立检验的物理结论，共用模型与证明在相关稿件间明确交叉引用。')
def entry(y,n,title,content,file):
    text(L,y,f'{n:02d}',16.5,teal,True,url=href(n,file))
    text(L+41,y,title,11.7,ink,True,url=href(n,file))
    yy=para(L+41,y+22,content,width-42,10.2,17.1)
    assert yy<y+80,yy-y
    line(L,y+83,R,y+83)
entry(157,6,'一条边的计时能排除多少种网络','在 n 态双向简单网络上，两个耗散下界之比的上确界为 n−2。可靠地测到比值大于 2，至少需要五态。只固定有效亲和力时，log 2 是增益能否随状态数无限增长的门槛。应补有限样本的排除检验。','timing.pdf')
entry(260,3,'从精确转移核到能测到的耗散','每帧平均走半圈的圆环，整部录像完全可逆，所有相容过阻尼扩散仍需耗散。理论难点是从一个时间间隔反演扩散张量。要把精确核的分类和单个负相关给出的实验下界分开。','stroboscopic.pdf')
entry(363,18,'增加隐藏状态，何时能降低耗散','Park 已经给出六态节省的子族。这里更有价值的是六态与七态的完整判据，以及两衰减率合并时固定状态预算与增长预算的定性差异。一般参数下不限状态数的精确最优值仍然开放。','完整记录的最低耗散/finite/finite.pdf')
entry(466,5,'一个电流的混合响应能否恢复整张网络','有些网络在给定所有一阶静态响应之后仍允许任意大的耗散。进一步联合改变状态能量与势垒，可以在一般位置重建双连通网络。单个读出仍然需要多个已标定控制，比较先例时要对齐实验能力。','response.pdf')
entry(569,13,'有分量的数学问题，单独找几何专家','同调基长度乘积稿给出 Balacheff、Karam 与 Parlier 猜想的证明候选。应先审分割、同时不交代表和整数提升。若证明经得起检验，优先考虑几何期刊。随机热力学应用可以作为独立推论。','length_product.pdf')
text(L,682,'其他稿件如何分组',11.3,ink,True)
para(L,706,'14、16、21 共享路径表示，15、19、20 共享慢区时钟。先明确哪些定理各自独立。07、10 的几何物理问题以及其余方向的评估见长版。',width,10.2,17,dim)
links(756,[('完整评估',full),('全部论文及计算',href(0,'README.md')),('交叉复核',href(0,'同行式复核与修改记录/README.md')),('Park 的六态先例','https://doi.org/10.5281/zenodo.25221744'),('长度乘积猜想','https://arxiv.org/abs/1810.08058')])
done()
c.save()
with pymupdf.open(out) as doc:
    assert len(doc)==4
    data=doc.tobytes(garbage=4,deflate=True,no_new_id=True,use_objstms=1)
out.write_bytes(data)
print('Saved',out.name,out.stat().st_size)
