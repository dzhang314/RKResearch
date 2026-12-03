module

public import RKCert.ReviewedNative.SDIRK8DonorGateChart

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.Program
open TwoSiteSquare
variable {K : Type*} [CommRing K]

def g (I : Data K) : K:=I.g
def h (I : Data K) : K:=I.h
def j (I : Data K) : K:=I.j
def m0 (I : Data K) : K:=I.T.m 0
def m1 (I : Data K) : K:=I.T.m 1
def m2 (I : Data K) : K:=I.T.m 2
def m3 (I : Data K) : K:=I.T.m 3
def m4 (I : Data K) : K:=I.T.m 4
def y0 (I : Data K) : K:=I.T.y0
def y1 (I : Data K) : K:=I.T.y1
def gap (I : Data K) : K:=(h I-j I)
def wa (I : Data K) : K:=(y1 I-(j I*y0 I))
def wb (I : Data K) : K:=((h I*y0 I)-y1 I)
def kh (I : Data K) : K:=(((g I^2)+((2*g I)*h I))-(h I^2))
def kj (I : Data K) : K:=(((g I^2)+((2*g I)*j I))-(j I^2))
def sq (I : Data K) : K:=((((m4 I-((4*g I)*m3 I))+((2*(g I^2))*m2 I))+((4*(g I^3))*m1 I))+((g I^4)*m0 I))
def w (I : Data K) : K:=(((gap I^2)*sq I)+((4*gap I)*((kh I*wa I)+(kj I*wb I))))
def ca (I : Data K) : K:=(4*(wa I^2))
def cb (I : Data K) : K:=(4*(wb I^2))
def mx (I : Data K) : K:=(((m4 I-(((2*g I)+j I)*m3 I))+(((((2*g I)*j I)+0)-(g I^2))*m2 I))-(((0-(g I^2))*j I)*m1 I))
def my (I : Data K) : K:=(((m4 I-(((2*g I)+h I)*m3 I))+(((((2*g I)*h I)+0)-(g I^2))*m2 I))-(((0-(g I^2))*h I)*m1 I))
def ux (I : Data K) : K:=(m2 I-(j I*m1 I))
def uy (I : Data K) : K:=(m2 I-(h I*m1 I))
def dx (I : Data K) : K:=((h I*((((h I^2)-((2*g I)*h I))+0)-(g I^2)))*(h I-j I))
def dy (I : Data K) : K:=((j I*((((j I^2)-((2*g I)*j I))+0)-(g I^2)))*(j I-h I))
def vx (I : Data K) : K:=(h I*(h I-j I))
def vy (I : Data K) : K:=(j I*(j I-h I))
def fc (I : Data K) : K:=((((w I*mx I)*my I)+((ca I*dx I)*my I))+((cb I*dy I)*mx I))
def fl (I : Data K) : K:=(((w I*((ux I*my I)+(mx I*uy I)))+(ca I*((vx I*my I)+(dx I*uy I))))+(cb I*((vy I*mx I)+(dy I*ux I))))
def fq (I : Data K) : K:=((((w I*ux I)*uy I)+((ca I*vx I)*uy I))+((cb I*vy I)*ux I))

theorem fc_true (I : Data K) : (pencil I.T I.g I.h I.j).c0=fc I:=rfl

theorem fl_true (I : Data K) : (pencil I.T I.g I.h I.j).c1=fl I:=rfl

theorem fq_true (I : Data K) : (pencil I.T I.g I.h I.j).c2=fq I:=rfl

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.Program
