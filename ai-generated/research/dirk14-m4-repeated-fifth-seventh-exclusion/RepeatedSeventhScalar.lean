module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.RepeatedSeventh
open Lean.Grind

variable {R : Type} [CommRing R]
def a (l x : R) := 588*l^2+560*l*x-280*l+25
def b (l x : R) := 6860*l^2*x-1372*l^2+6720*l*x^2-4760*l*x+560*l+225*x-25
def u (l x : R) := 84*l*x-42*l+70*x^2-70*x+15
def v (l x : R) := 70*l*x-28*l+60*x^2-55*x+10
def c (l x : R) := 70*l*x^2-70*l*x+14*l+70*x^3-105*x^2+45*x-5

theorem sixth_cross (l x : R) :
    b l x*u l x-7*x*a l x*v l x =
      3*c l x*(1372*l^2+1120*l*x-560*l+25) := by
  unfold a b u v c
  grind only

theorem equal_clock_difference (a w₁ w₂ h : R)
    (g₁ : a+w₁*h=0) (g₂ : a+w₂*h=0) :
    (w₁-w₂)*h=0 := by
  calc
    _ = (a+w₁*h)-(a+w₂*h) := by grind only
    _ = 0 := by rw [g₁,g₂]; grind only

theorem terminal_cross (d q u a x w : R)
    (h : x*d=q*w) (g : u=w*a) : q*u-x*d*a=0 := by
  calc
    q*u-x*d*a=q*(w*a)-(x*d)*a := by rw [g]
    _ = 0 := by rw [h]; grind only
end RKResearch.DIRK14.M4.RepeatedSeventh
#print axioms RKResearch.DIRK14.M4.RepeatedSeventh.sixth_cross
#print axioms RKResearch.DIRK14.M4.RepeatedSeventh.equal_clock_difference
#print axioms RKResearch.DIRK14.M4.RepeatedSeventh.terminal_cross

end
