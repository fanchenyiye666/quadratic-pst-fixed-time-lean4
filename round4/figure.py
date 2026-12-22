"""Vector illustration for the local mathematical draft. Requires ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
target=Path(__file__).with_name("fibres.pdf")
p=Canvas(str(target),pagesize=(416,104),invariant=True)
p.setAuthor("")
p.setTitle("Internal and endpoint adjacency blocks")
ink,accent,gray,pale=map(HexColor,["#183945","#006660","#667F87","#D8E3E4"])
def label(x,y,t,font="Helvetica",size=8,colour=ink):
    p.setFillColor(colour)
    p.setFont(font,size)
    p.drawCentredString(x,y,t)
def dot(x,y,r=2.2,colour=accent):
    p.setFillColor(colour)
    p.circle(x,y,r,stroke=0,fill=1)
def line(x,y,z,w,c=gray,l=0.65):
    p.setStrokeColor(c)
    p.setLineWidth(l)
    p.line(x,y,z,w)
def arrow(x,y,z):
    line(x,y,z,y,ink,.75)
    for k in (-1,1):
        line(z-4,y+k*2,z,y,ink,.75)
def pair(a,b,y,c):
    line(a,y,b,y,gray,1.3)
    dot(a,y,3.8,ink)
    dot(b,y,3.8,ink)
    label((a+b)/2,y+5,str(c),"Times-Italic",11)
label(103,93,"Interior link","Helvetica-Bold",9)
label(315,93,"Endpoint link","Helvetica-Bold",9)
line(211,8,211,95,pale,.8)
pair(12,48,46,2)
arrow(65,46,88)
for a in range(9):
    label(103,73-7.5*a,str(a),size=6.6,colour=gray)
    label(116+7.5*a,82,str(a),size=6.6,colour=gray)
    for b in range(9):
        yes=(a+b)%9<6
        dot(116+7.5*b,75-7.5*a,2.4 if yes else 1,accent if yes else pale)
pair(230,265,46,1)
arrow(282,46,305)
for b in range(9):
    line(328,46,390,12+8.5*b)
    dot(390,12+8.5*b,2.8)
dot(328,46,4,ink)
p.showPage()
p.save()
