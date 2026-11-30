module

public import Init

@[expose] public section

namespace ERK11ClockDecoder
open Lean.Grind
variable {K : Type} [CommRing K]
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def decoderScale (w : K) := (48:K)*w*(w-1)*(w-2)

def rawNum {K : Type} [CommRing K] (w : K) (i j : Nat) : K :=
  match i,j with
  | 0,0 => (1:K)
  | 0,1 => (-(2:K)) + ((-(3:K))*w)
  | 0,2 => (3:K) + ((1:K)*w)
  | 0,3 => (-(1:K))
  | 0,4 => (0:K)
  | 1,0 => (0:K)
  | 1,1 => (0:K)
  | 1,2 => (0:K)
  | 1,3 => (0:K)
  | 1,4 => (0:K)
  | 2,0 => (0:K)
  | 2,1 => ((1:K)*w)
  | 2,2 => (-(2:K)) + ((-(1:K))*w)
  | 2,3 => (1:K)
  | 2,4 => (0:K)
  | 3,0 => (0:K)
  | 3,1 => ((-(1:K))*w)
  | 3,2 => (2:K) + ((3:K)*w)
  | 3,3 => (-(18:K)) + ((-(5:K))*w)
  | 3,4 => (1:K)
  | 4,0 => (0:K)
  | 4,1 => ((1:K)*w)
  | 4,2 => (-(1:K)) + ((-(2:K))*w)
  | 4,3 => (12:K) + ((5:K)*w)
  | 4,4 => (-(1:K))
  | 5,0 => (0:K)
  | 5,1 => (1:K) + ((1:K)*w)
  | 5,2 => (-(2:K)) + ((-(1:K))*w)
  | 5,3 => (5:K) + ((1:K)*w)
  | 5,4 => (-(1:K))
  | 6,0 => (0:K)
  | 6,1 => (-(1:K))
  | 6,2 => (1:K) + ((1:K)*w)
  | 6,3 => (-(4:K)) + ((-(1:K))*w)
  | 6,4 => (1:K)
  | _,_ => 0

def rawDen {K : Type} [CommRing K] (w : K) (i j : Nat) : K :=
  match i,j with
  | 0,0 => (1:K)
  | 0,1 => ((4:K)*w)
  | 0,2 => ((6:K)*w)
  | 0,3 => ((8:K)*w)
  | 0,4 => (1:K)
  | 1,0 => (1:K)
  | 1,1 => (1:K)
  | 1,2 => (1:K)
  | 1,3 => (1:K)
  | 1,4 => (1:K)
  | 2,0 => (1:K)
  | 2,1 => (-(1:K)) + ((1:K)*w)
  | 2,2 => (-(3:K)) + ((3:K)*w)
  | 2,3 => (-(4:K)) + ((4:K)*w)
  | 2,4 => (1:K)
  | 3,0 => (1:K)
  | 3,1 => (-(4:K)) + ((2:K)*w)
  | 3,2 => (-(12:K)) + ((6:K)*w)
  | 3,3 => (-(96:K)) + ((48:K)*w)
  | 3,4 => (-(24:K)) + ((12:K)*w)
  | 4,0 => (1:K)
  | 4,1 => (-(8:K)) + ((4:K)*w)
  | 4,2 => (-(12:K)) + ((6:K)*w)
  | 4,3 => (-(96:K)) + ((48:K)*w)
  | 4,4 => (-(24:K)) + ((12:K)*w)
  | 5,0 => (1:K)
  | 5,1 => ((2:K)*w) + ((-(3:K))*w^2) + ((1:K)*w^3)
  | 5,2 => ((2:K)*w) + ((-(3:K))*w^2) + ((1:K)*w^3)
  | 5,3 => ((8:K)*w) + ((-(12:K))*w^2) + ((4:K)*w^3)
  | 5,4 => ((8:K)*w) + ((-(12:K))*w^2) + ((4:K)*w^3)
  | 6,0 => (1:K)
  | 6,1 => (2:K) + ((-(3:K))*w) + ((1:K)*w^2)
  | 6,2 => ((2:K)*w) + ((-(3:K))*w^2) + ((1:K)*w^3)
  | 6,3 => ((8:K)*w) + ((-(12:K))*w^2) + ((4:K)*w^3)
  | 6,4 => ((8:K)*w) + ((-(12:K))*w^2) + ((4:K)*w^3)
  | _,_ => 1

def rawQuot {K : Type} [CommRing K] (w : K) (i j : Nat) : K :=
  match i,j with
  | 0,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 0,1 => (24:K) + ((-(36:K))*w) + ((12:K)*w^2)
  | 0,2 => (16:K) + ((-(24:K))*w) + ((8:K)*w^2)
  | 0,3 => (12:K) + ((-(18:K))*w) + ((6:K)*w^2)
  | 0,4 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 1,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 1,1 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 1,2 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 1,3 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 1,4 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 2,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 2,1 => ((-(96:K))*w) + ((48:K)*w^2)
  | 2,2 => ((-(32:K))*w) + ((16:K)*w^2)
  | 2,3 => ((-(24:K))*w) + ((12:K)*w^2)
  | 2,4 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 3,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 3,1 => ((-(24:K))*w) + ((24:K)*w^2)
  | 3,2 => ((-(8:K))*w) + ((8:K)*w^2)
  | 3,3 => ((-(1:K))*w) + ((1:K)*w^2)
  | 3,4 => ((-(4:K))*w) + ((4:K)*w^2)
  | 4,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 4,1 => ((-(12:K))*w) + ((12:K)*w^2)
  | 4,2 => ((-(8:K))*w) + ((8:K)*w^2)
  | 4,3 => ((-(1:K))*w) + ((1:K)*w^2)
  | 4,4 => ((-(4:K))*w) + ((4:K)*w^2)
  | 5,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 5,1 => (48:K)
  | 5,2 => (48:K)
  | 5,3 => (12:K)
  | 5,4 => (12:K)
  | 6,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 6,1 => ((48:K)*w)
  | 6,2 => (48:K)
  | 6,3 => (12:K)
  | 6,4 => (12:K)
  | _,_ => 0

def rawCleared {K : Type} [CommRing K] (w : K) (i j : Nat) : K :=
  match i,j with
  | 0,0 => ((96:K)*w) + ((-(144:K))*w^2) + ((48:K)*w^3)
  | 0,1 => (-(48:K)) + ((84:K)*w^2) + ((-(36:K))*w^3)
  | 0,2 => (48:K) + ((-(56:K))*w) + ((8:K)*w^3)
  | 0,3 => (-(12:K)) + ((18:K)*w) + ((-(6:K))*w^2)
  | 0,4 => (0:K)
  | 1,0 => (0:K)
  | 1,1 => (0:K)
  | 1,2 => (0:K)
  | 1,3 => (0:K)
  | 1,4 => (0:K)
  | 2,0 => (0:K)
  | 2,1 => ((-(96:K))*w^2) + ((48:K)*w^3)
  | 2,2 => ((64:K)*w) + ((-(16:K))*w^3)
  | 2,3 => ((-(24:K))*w) + ((12:K)*w^2)
  | 2,4 => (0:K)
  | 3,0 => (0:K)
  | 3,1 => ((24:K)*w^2) + ((-(24:K))*w^3)
  | 3,2 => ((-(16:K))*w) + ((-(8:K))*w^2) + ((24:K)*w^3)
  | 3,3 => ((18:K)*w) + ((-(13:K))*w^2) + ((-(5:K))*w^3)
  | 3,4 => ((-(4:K))*w) + ((4:K)*w^2)
  | 4,0 => (0:K)
  | 4,1 => ((-(12:K))*w^2) + ((12:K)*w^3)
  | 4,2 => ((8:K)*w) + ((8:K)*w^2) + ((-(16:K))*w^3)
  | 4,3 => ((-(12:K))*w) + ((7:K)*w^2) + ((5:K)*w^3)
  | 4,4 => ((4:K)*w) + ((-(4:K))*w^2)
  | 5,0 => (0:K)
  | 5,1 => (48:K) + ((48:K)*w)
  | 5,2 => (-(96:K)) + ((-(48:K))*w)
  | 5,3 => (60:K) + ((12:K)*w)
  | 5,4 => (-(12:K))
  | 6,0 => (0:K)
  | 6,1 => ((-(48:K))*w)
  | 6,2 => (48:K) + ((48:K)*w)
  | 6,3 => (-(48:K)) + ((-(12:K))*w)
  | 6,4 => (12:K)
  | _,_ => 0

def pivots (w : K) : List K := [decoderScale w,
  rawDen w 0 0, rawDen w 0 1, rawDen w 0 2, rawDen w 0 3, rawDen w 2 1, rawDen w 2 2, rawDen w 2 3, rawDen w 3 1, rawDen w 3 2, rawDen w 3 3, rawDen w 3 4, rawDen w 4 1, rawDen w 5 1, rawDen w 5 3, rawDen w 6 1]

def good (w : K) (iv : K→K) : Prop := ∀ a ∈ pivots w,a*iv a=1
def coefficient (w : K) (iv : K→K) (i j : Nat) := rawNum w i j * iv (rawDen w i j)
def sum7 (g : Nat→K) := g 0+g 1+g 2+g 3+g 4+g 5+g 6

private theorem multiplyClear (D n d q di : K) (h : d*di=1) (f : D=q*d) :
    D*(n*di)=q*n := by
  rw [f]
  calc
    _ = (q*n)*(d*di) := by grind
    _ = _ := by rw [h]; grind

private theorem takeUnit (D dInv v u : K) (h : D*dInv=1) (f : D*v=D*u) :
    v=u := by
  calc
    _ = (D*v)*dInv := by grind
    _ = _ := by rw [f]; grind

theorem column0 (w : K) (iv : K→K) (h : good w iv) :
    sum7 (fun i => coefficient w iv i 0) = 1 := by
  have hu : decoderScale w*iv (decoderScale w)=1 := h _ (by simp [pivots])
  have h0 : decoderScale w * coefficient w iv 0 0 = rawCleared w 0 0 := by
    have hd := h (rawDen w 0 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 0 0*rawDen w 0 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h1 : decoderScale w * coefficient w iv 1 0 = rawCleared w 1 0 := by
    have hd := h (rawDen w 1 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 1 0*rawDen w 1 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h2 : decoderScale w * coefficient w iv 2 0 = rawCleared w 2 0 := by
    have hd := h (rawDen w 2 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 2 0*rawDen w 2 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h3 : decoderScale w * coefficient w iv 3 0 = rawCleared w 3 0 := by
    have hd := h (rawDen w 3 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 3 0*rawDen w 3 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h4 : decoderScale w * coefficient w iv 4 0 = rawCleared w 4 0 := by
    have hd := h (rawDen w 4 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 4 0*rawDen w 4 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h5 : decoderScale w * coefficient w iv 5 0 = rawCleared w 5 0 := by
    have hd := h (rawDen w 5 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 5 0*rawDen w 5 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h6 : decoderScale w * coefficient w iv 6 0 = rawCleared w 6 0 := by
    have hd := h (rawDen w 6 0) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 6 0*rawDen w 6 0 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  apply takeUnit (decoderScale w) (iv (decoderScale w)) _ _ hu
  have dist : decoderScale w * sum7 (fun i => coefficient w iv i 0) =
      decoderScale w * coefficient w iv 0 0 + decoderScale w * coefficient w iv 1 0 + decoderScale w * coefficient w iv 2 0 + decoderScale w * coefficient w iv 3 0 + decoderScale w * coefficient w iv 4 0 + decoderScale w * coefficient w iv 5 0 + decoderScale w * coefficient w iv 6 0 := by unfold sum7; grind
  rw [dist,h0,h1,h2,h3,h4,h5,h6]
  simp only [rawCleared,decoderScale]; grind

theorem column1 (w : K) (iv : K→K) (h : good w iv) :
    sum7 (fun i => coefficient w iv i 1) = 0 := by
  have hu : decoderScale w*iv (decoderScale w)=1 := h _ (by simp [pivots])
  have h0 : decoderScale w * coefficient w iv 0 1 = rawCleared w 0 1 := by
    have hd := h (rawDen w 0 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 0 1*rawDen w 0 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h1 : decoderScale w * coefficient w iv 1 1 = rawCleared w 1 1 := by
    have hd := h (rawDen w 1 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 1 1*rawDen w 1 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h2 : decoderScale w * coefficient w iv 2 1 = rawCleared w 2 1 := by
    have hd := h (rawDen w 2 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 2 1*rawDen w 2 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h3 : decoderScale w * coefficient w iv 3 1 = rawCleared w 3 1 := by
    have hd := h (rawDen w 3 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 3 1*rawDen w 3 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h4 : decoderScale w * coefficient w iv 4 1 = rawCleared w 4 1 := by
    have hd := h (rawDen w 4 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 4 1*rawDen w 4 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h5 : decoderScale w * coefficient w iv 5 1 = rawCleared w 5 1 := by
    have hd := h (rawDen w 5 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 5 1*rawDen w 5 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h6 : decoderScale w * coefficient w iv 6 1 = rawCleared w 6 1 := by
    have hd := h (rawDen w 6 1) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 6 1*rawDen w 6 1 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  apply takeUnit (decoderScale w) (iv (decoderScale w)) _ _ hu
  have dist : decoderScale w * sum7 (fun i => coefficient w iv i 1) =
      decoderScale w * coefficient w iv 0 1 + decoderScale w * coefficient w iv 1 1 + decoderScale w * coefficient w iv 2 1 + decoderScale w * coefficient w iv 3 1 + decoderScale w * coefficient w iv 4 1 + decoderScale w * coefficient w iv 5 1 + decoderScale w * coefficient w iv 6 1 := by unfold sum7; grind
  rw [dist,h0,h1,h2,h3,h4,h5,h6]
  simp only [rawCleared,decoderScale]; grind

theorem column2 (w : K) (iv : K→K) (h : good w iv) :
    sum7 (fun i => coefficient w iv i 2) = 0 := by
  have hu : decoderScale w*iv (decoderScale w)=1 := h _ (by simp [pivots])
  have h0 : decoderScale w * coefficient w iv 0 2 = rawCleared w 0 2 := by
    have hd := h (rawDen w 0 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 0 2*rawDen w 0 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h1 : decoderScale w * coefficient w iv 1 2 = rawCleared w 1 2 := by
    have hd := h (rawDen w 1 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 1 2*rawDen w 1 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h2 : decoderScale w * coefficient w iv 2 2 = rawCleared w 2 2 := by
    have hd := h (rawDen w 2 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 2 2*rawDen w 2 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h3 : decoderScale w * coefficient w iv 3 2 = rawCleared w 3 2 := by
    have hd := h (rawDen w 3 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 3 2*rawDen w 3 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h4 : decoderScale w * coefficient w iv 4 2 = rawCleared w 4 2 := by
    have hd := h (rawDen w 4 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 4 2*rawDen w 4 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h5 : decoderScale w * coefficient w iv 5 2 = rawCleared w 5 2 := by
    have hd := h (rawDen w 5 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 5 2*rawDen w 5 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h6 : decoderScale w * coefficient w iv 6 2 = rawCleared w 6 2 := by
    have hd := h (rawDen w 6 2) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 6 2*rawDen w 6 2 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  apply takeUnit (decoderScale w) (iv (decoderScale w)) _ _ hu
  have dist : decoderScale w * sum7 (fun i => coefficient w iv i 2) =
      decoderScale w * coefficient w iv 0 2 + decoderScale w * coefficient w iv 1 2 + decoderScale w * coefficient w iv 2 2 + decoderScale w * coefficient w iv 3 2 + decoderScale w * coefficient w iv 4 2 + decoderScale w * coefficient w iv 5 2 + decoderScale w * coefficient w iv 6 2 := by unfold sum7; grind
  rw [dist,h0,h1,h2,h3,h4,h5,h6]
  simp only [rawCleared,decoderScale]; grind

theorem column3 (w : K) (iv : K→K) (h : good w iv) :
    sum7 (fun i => coefficient w iv i 3) = 0 := by
  have hu : decoderScale w*iv (decoderScale w)=1 := h _ (by simp [pivots])
  have h0 : decoderScale w * coefficient w iv 0 3 = rawCleared w 0 3 := by
    have hd := h (rawDen w 0 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 0 3*rawDen w 0 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h1 : decoderScale w * coefficient w iv 1 3 = rawCleared w 1 3 := by
    have hd := h (rawDen w 1 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 1 3*rawDen w 1 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h2 : decoderScale w * coefficient w iv 2 3 = rawCleared w 2 3 := by
    have hd := h (rawDen w 2 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 2 3*rawDen w 2 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h3 : decoderScale w * coefficient w iv 3 3 = rawCleared w 3 3 := by
    have hd := h (rawDen w 3 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 3 3*rawDen w 3 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h4 : decoderScale w * coefficient w iv 4 3 = rawCleared w 4 3 := by
    have hd := h (rawDen w 4 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 4 3*rawDen w 4 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h5 : decoderScale w * coefficient w iv 5 3 = rawCleared w 5 3 := by
    have hd := h (rawDen w 5 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 5 3*rawDen w 5 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h6 : decoderScale w * coefficient w iv 6 3 = rawCleared w 6 3 := by
    have hd := h (rawDen w 6 3) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 6 3*rawDen w 6 3 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  apply takeUnit (decoderScale w) (iv (decoderScale w)) _ _ hu
  have dist : decoderScale w * sum7 (fun i => coefficient w iv i 3) =
      decoderScale w * coefficient w iv 0 3 + decoderScale w * coefficient w iv 1 3 + decoderScale w * coefficient w iv 2 3 + decoderScale w * coefficient w iv 3 3 + decoderScale w * coefficient w iv 4 3 + decoderScale w * coefficient w iv 5 3 + decoderScale w * coefficient w iv 6 3 := by unfold sum7; grind
  rw [dist,h0,h1,h2,h3,h4,h5,h6]
  simp only [rawCleared,decoderScale]; grind

theorem column4 (w : K) (iv : K→K) (h : good w iv) :
    sum7 (fun i => coefficient w iv i 4) = 0 := by
  have hu : decoderScale w*iv (decoderScale w)=1 := h _ (by simp [pivots])
  have h0 : decoderScale w * coefficient w iv 0 4 = rawCleared w 0 4 := by
    have hd := h (rawDen w 0 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 0 4*rawDen w 0 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h1 : decoderScale w * coefficient w iv 1 4 = rawCleared w 1 4 := by
    have hd := h (rawDen w 1 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 1 4*rawDen w 1 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h2 : decoderScale w * coefficient w iv 2 4 = rawCleared w 2 4 := by
    have hd := h (rawDen w 2 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 2 4*rawDen w 2 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h3 : decoderScale w * coefficient w iv 3 4 = rawCleared w 3 4 := by
    have hd := h (rawDen w 3 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 3 4*rawDen w 3 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h4 : decoderScale w * coefficient w iv 4 4 = rawCleared w 4 4 := by
    have hd := h (rawDen w 4 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 4 4*rawDen w 4 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h5 : decoderScale w * coefficient w iv 5 4 = rawCleared w 5 4 := by
    have hd := h (rawDen w 5 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 5 4*rawDen w 5 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  have h6 : decoderScale w * coefficient w iv 6 4 = rawCleared w 6 4 := by
    have hd := h (rawDen w 6 4) (by simp [pivots,rawDen])
    have hf : decoderScale w=rawQuot w 6 4*rawDen w 6 4 := by
      simp only [decoderScale,rawQuot,rawDen]; grind
    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]
    simp only [rawQuot,rawNum,rawCleared]; grind
  apply takeUnit (decoderScale w) (iv (decoderScale w)) _ _ hu
  have dist : decoderScale w * sum7 (fun i => coefficient w iv i 4) =
      decoderScale w * coefficient w iv 0 4 + decoderScale w * coefficient w iv 1 4 + decoderScale w * coefficient w iv 2 4 + decoderScale w * coefficient w iv 3 4 + decoderScale w * coefficient w iv 4 4 + decoderScale w * coefficient w iv 5 4 + decoderScale w * coefficient w iv 6 4 := by unfold sum7; grind
  rw [dist,h0,h1,h2,h3,h4,h5,h6]
  simp only [rawCleared,decoderScale]; grind


/-- Actual decoder uses only the five positive-power columns, degree one through five. -/
def rowValue (w : K) (iv : K→K) (x : K) (i : Nat) :=
  coefficient w iv i 0*x+coefficient w iv i 1*x^2+coefficient w iv i 2*x^3+
  coefficient w iv i 3*x^4+coefficient w iv i 4*x^5

def rowDerivative (w : K) (iv : K→K) (x : K) (i : Nat) :=
  coefficient w iv i 0+2*coefficient w iv i 1*x+3*coefficient w iv i 2*x^2+
  4*coefficient w iv i 3*x^3+5*coefficient w iv i 4*x^4

theorem values_sum (w : K) (iv : K→K) (x : K) (h : good w iv) :
    sum7 (rowValue w iv x)=x := by
  have hl : sum7 (rowValue w iv x) =
    sum7 (fun i => coefficient w iv i 0)*x+
    sum7 (fun i => coefficient w iv i 1)*x^2+
    sum7 (fun i => coefficient w iv i 2)*x^3+
    sum7 (fun i => coefficient w iv i 3)*x^4+
    sum7 (fun i => coefficient w iv i 4)*x^5 := by unfold sum7 rowValue; grind
  rw [hl,column0 w iv h,column1 w iv h,column2 w iv h,column3 w iv h,column4 w iv h]
  grind

theorem derivatives_sum (w : K) (iv : K→K) (x : K) (h : good w iv) :
    sum7 (rowDerivative w iv x)=1 := by
  have hl : sum7 (rowDerivative w iv x) =
    sum7 (fun i => coefficient w iv i 0)+
    2*sum7 (fun i => coefficient w iv i 1)*x+
    3*sum7 (fun i => coefficient w iv i 2)*x^2+
    4*sum7 (fun i => coefficient w iv i 3)*x^3+
    5*sum7 (fun i => coefficient w iv i 4)*x^4 := by unfold sum7 rowDerivative; grind
  rw [hl,column0 w iv h,column1 w iv h,column2 w iv h,column3 w iv h,column4 w iv h]
  grind

/-- The model's literal mixed sixth and seventh basis columns. -/
def mix (m : K) (f : Nat→K) (i : Nat) : K :=
  if i=5 then f 5-m*f 6 else if i=6 then (1+m)*f 6 else f i

theorem mix_sum (m : K) (f : Nat→K) :
    sum7 (mix m f)=sum7 f := by
  simp [sum7,mix]; grind

theorem mixed_values_sum (w : K) (iv : K→K) (m x : K) (h : good w iv) :
    sum7 (mix m (rowValue w iv x))=x := by
  rw [mix_sum,values_sum w iv x h]

theorem mixed_derivatives_sum (w : K) (iv : K→K) (m x : K) (h : good w iv) :
    sum7 (mix m (rowDerivative w iv x))=1 := by
  rw [mix_sum,derivatives_sum w iv x h]

def tapColumn : List (K × (Nat→K)) → (Nat→K)
  | [] => fun _ => 0
  | (a,g)::rest => fun i => a*g i+tapColumn rest i

def tapMass : List (K × (Nat→K))→K
  | [] => 0
  | (a,_)::rest => a+tapMass rest

/-- Every derivative donor has unit row sum, so its clock contributions
cancel the same actual high-to-high tap. -/
theorem tap_conservation (previous : List (K × (Nat→K)))
    (h : ∀ q ∈ previous,sum7 q.2=1) :
    sum7 (tapColumn previous)=tapMass previous := by
  induction previous with
  | nil => simp [sum7,tapColumn,tapMass]; grind
  | cons p rest ih =>
    obtain ⟨a,g⟩ := p
    have hg := h (a,g) (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    have hd : sum7 (tapColumn ((a,g)::rest)) =
        a*sum7 g + sum7 (tapColumn rest) := by
      have hu : tapColumn ((a,g)::rest) =
          (fun i => a*g i+tapColumn rest i) := rfl
      rw [hu]
      unfold sum7
      grind
    rw [hd,hg,ht]
    change a*1+tapMass rest=a+tapMass rest
    grind

theorem high_clock (scale x : K) (B : Nat→K)
    (previous : List (K × (Nat→K))) (hB : sum7 B=x)
    (hP : ∀ q ∈ previous,sum7 q.2=1) :
    sum7 (fun i => scale*B i-tapColumn previous i)+tapMass previous=scale*x := by
  have hl : sum7 (fun i => scale*B i-tapColumn previous i) =
      scale*sum7 B-sum7 (tapColumn previous) := by unfold sum7; grind
  rw [hl,hB,tap_conservation previous hP]; grind

#print axioms values_sum
#print axioms derivatives_sum
#print axioms mixed_values_sum
#print axioms mixed_derivatives_sum
#print axioms high_clock
end ERK11ClockDecoder

