"""Vector diagrams for the manuscript. Generating the figures uses ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import reportlab
fontdir=Path(reportlab.__file__).parent/'fonts'
for face in ('Vera', 'VeraBd'):
    pdfmetrics.registerFont(TTFont(face,str(fontdir/(face+'.ttf'))))
navy='#16344C'
green='#097968'
light='#DEEBF1'
fog='#D1EAE4'
mid='#476579'
grey='#B7C8D1'
def new(path,name,w,h):
    global c
    c=Canvas(path,pagesize=(w,h),invariant=1,initialFontName='Vera')
    c.setTitle(name)
    c.setAuthor('')
def line(x0,y0,x1,y1,col=grey,lw=.6):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
    c.line(x0,y0,x1,y1)
def txt(x,y,t,size=9,col=navy,b=False,center=True):
    c.setFont('VeraBd' if b else 'Vera',size);c.setFillColor(HexColor(col))
    if center:c.drawCentredString(x,y,t)
    else:c.drawString(x,y,t)
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,fill=1,stroke=0)
new('domains.pdf','Four windows at g=4.9 and gamma=1.2',456,150)
X=lambda x:31+24.6*x
Y=lambda y:51+16*y
for j in range(17):
    line(X(j),Y(-1.8),X(j),Y(5.9),'#E3EBEF')
    if j in [0,3,4,7,8,9,11,12,13,15,16]:txt(X(j),7,str(j),8,mid)
for k in [-1,0,1,2,3,4,5]:
    line(X(0),Y(k),X(16),Y(k),'#E3EBEF')
    txt(X(0)-11,Y(k)-3,str(k),8,mid)
line(X(0),Y(-1.8),X(16)+4,Y(-1.8),mid,.75)
line(X(0),Y(-1.8),X(0),Y(5.9),mid,.75)
txt(441,18,'x / p',9,navy,True)
txt(11,138,'S',9,navy,True)
for i,segs in enumerate([[(0,3)],[(4,7)],[(8,9),(11,12)],[(12,13),(15,16)]]):
    j=1.2*i
    d=[1.5,1.725,1.95,1.95][i]
    for a,b in segs:
        collections=[(j-d,j+d)] if i<2 else [(j-d,j-d+1),(j+d-1,j+d)]
        for l,u in collections:
            x,y=X(a),Y(l)
            w,h=X(b)-x,Y(u)-y
            rect(x+.35,y,w-.70,h,navy if i<2 else green)
            for v in range(a+1,b):
                line(X(v),y,X(v),y+h,'#496379',.45)
            txt(x+w/2,y+h/2-3,str(i),10,'#FFFFFF',True)
        if i>=2:
            c.setDash([2,2])
            line(X(a+.5),Y(j-d+1)+1,X(a+.5),Y(j+d-1)-1,'#88B8AD',.7)
            c.setDash([])
c.showPage();c.save()

new('overlap.pdf','Four phases on a circle modulo one',430,71)
X=lambda x:23+380*x
for x,lab in [(0,'0'),(.15,'0.15'),(.5,'0.50'),(.65,'0.65'),(1,'1')]:
    line(X(x),20,X(x),53,'#C0D0D6',.7)
    txt(X(x),7,lab,9,mid)
for x,y,t in [(0,.15,'0.15'),(.15,.5,'0.35'),(.5,.65,'0.15'),(.65,1,'0.35')]:
    col=green if y-x<.2 else navy
    line(X(x),36,X(y),36,col,3)
    txt(X((x+y)/2),52,t,9,col,True)
for x in (0,.15,.5,.65,1):
    c.setStrokeColor(HexColor(navy));c.setFillColorRGB(1,1,1)
    c.setLineWidth(1.2);c.circle(X(x),36,3.3,stroke=1,fill=1)
c.showPage();c.save()
