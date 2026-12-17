import Mathlib.Tactic.LinearCombination
import SevenVertexGram
import SupportingQuartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChenDokovic
open scoped BigOperators

def cornerValue (f : ℝ → ℝ → ℝ → ℝ) (i : Fin 7) : ℝ :=
  f (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2

def multi7 (a b c d e f g x y z : ℝ) : ℝ :=
  a+b*x+c*y+d*z+e*x*y+f*x*z+g*y*z

def multi8 (a b c d e f g h x y z : ℝ) : ℝ :=
  multi7 a b c d e f g x y z+h*x*y*z

/-- A degree≤2 squarefree coefficient cannot be supported only at the
omitted cube vertex: its x*y*z Fourier coefficient is zero. -/
theorem multi7_eighth_zero (a b c d e f g : ℝ)
    (h : ∀ i : Fin 7, cornerValue (multi7 a b c d e f g) i = 0) :
    multi7 a b c d e f g 1 1 1 = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  change multi7 a b c d e f g (-1) (-1) (-1) = 0 at h0
  change multi7 a b c d e f g (-1) (-1) 1 = 0 at h1
  change multi7 a b c d e f g (-1) 1 (-1) = 0 at h2
  change multi7 a b c d e f g (-1) 1 1 = 0 at h3
  change multi7 a b c d e f g 1 (-1) (-1) = 0 at h4
  change multi7 a b c d e f g 1 (-1) 1 = 0 at h5
  change multi7 a b c d e f g 1 1 (-1) = 0 at h6
  norm_num [cornerValue,cubeVertex,multi7] at h0 h1 h2 h3 h4 h5 h6 ⊢
  linarith

/-- Exact Fourier-character invertibility on the eight cube vertices. -/
theorem multi8_all_coeff_zero (a b c d e f g k : ℝ)
    (h : ∀ i : Fin 7, cornerValue (multi8 a b c d e f g k) i = 0)
    (h7 : multi8 a b c d e f g k 1 1 1 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ k=0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  change multi8 a b c d e f g k (-1) (-1) (-1) = 0 at h0
  change multi8 a b c d e f g k (-1) (-1) 1 = 0 at h1
  change multi8 a b c d e f g k (-1) 1 (-1) = 0 at h2
  change multi8 a b c d e f g k (-1) 1 1 = 0 at h3
  change multi8 a b c d e f g k 1 (-1) (-1) = 0 at h4
  change multi8 a b c d e f g k 1 (-1) 1 = 0 at h5
  change multi8 a b c d e f g k 1 1 (-1) = 0 at h6
  norm_num [cornerValue,cubeVertex,multi8,multi7] at h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith⟩

theorem multi7_all_coeff_zero (a b c d e f g : ℝ)
    (h : ∀ i : Fin 7, cornerValue (multi7 a b c d e f g) i = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 := by
  have hh := multi8_all_coeff_zero a b c d e f g 0
    (by simpa [cornerValue,multi8] using h)
    (by simpa [multi8] using multi7_eighth_zero a b c d e f g h)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,
    hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1⟩

/-- At the seven retained corners H and all first ambient directional
derivatives vanish. The latter implies the two needed tangent derivatives. -/
def Hlinear (x y z dx dy dz : ℝ) : ℝ :=
  dx*(1+y)*(1+z)*(x+y+z-1)+
  (1+x)*dy*(1+z)*(x+y+z-1)+
  (1+x)*(1+y)*dz*(x+y+z-1)+
  (1+x)*(1+y)*(1+z)*(dx+dy+dz)

theorem H_at_corners (i : Fin 7) (dx dy dz : ℝ) :
    cornerValue H i = 0 ∧
    Hlinear (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2 dx dy dz = 0 := by
  fin_cases i <;> norm_num [cornerValue,cubeVertex,H,Hlinear]

theorem H_at_omitted : H 1 1 1 = 16 := by norm_num [H]

#print axioms multi7_eighth_zero
#print axioms multi8_all_coeff_zero
#print axioms multi7_all_coeff_zero
#print axioms H_at_corners
end ChenDokovic

namespace ChenDokovic

/-- Exact reduced-coordinate expression for the omitted-corner correction
on the sphere, including both linear q coefficients. -/
theorem H_reduced (x y z : ℝ) (hs : x^2+y^2+z^2=3) :
    H x y z =
      multi8 2 2 2 2 2 2 2 2 x y z +
      q x * multi7 0 (-1) 0 1 (-1) 0 1 x y z +
      q y * multi7 0 0 (-1) 1 (-1) 1 0 x y z := by
  unfold H q multi8 multi7
  linear_combination ((1+x)*(1+y))*hs

#print axioms H_reduced
end ChenDokovic

namespace ChenDokovic

def lowEval (v : Fin 7 → ℝ) := multi7 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
def cubicEval (v : Fin 8 → ℝ) := multi8 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)

theorem lowEval_zero (v : Fin 7 → ℝ) (h : ∀ i, cornerValue (lowEval v) i = 0) :
    ∀ x y z, lowEval v x y z = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := multi7_all_coeff_zero
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) h
  intro x y z
  simp [lowEval,multi7,h0,h1,h2,h3,h4,h5,h6]

theorem cubicEval_zero (v : Fin 8 → ℝ) (h : ∀ i, cornerValue (cubicEval v) i = 0)
    (h' : cubicEval v 1 1 1 = 0) : ∀ x y z, cubicEval v x y z = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := multi8_all_coeff_zero
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) h h'
  intro x y z
  simp [cubicEval,multi8,multi7,h0,h1,h2,h3,h4,h5,h6,h7]

/--
Take a reduced expansion of F-dH, where d is the removed corner's value
divided by 16. Its value and two first-order coefficients in q₁,q₂ at
the retained points force every coefficient outside the four generators
to vanish. Here hL and hM are the two chart-derivative equations after
the multilinear value term has been eliminated.
-/
theorem doubleZero_span_from_reduced (F : ℝ → ℝ → ℝ → ℝ)
    (C : Fin 8 → ℝ) (L M : Fin 7 → ℝ) (a b c d : ℝ)
    (hd : d = F 1 1 1 / 16)
    (hreduce : ∀ x y z, x^2+y^2+z^2=3 →
      F x y z-d*H x y z = cubicEval C x y z + q x*lowEval L x y z +
        q y*lowEval M x y z + a*(q x)^2+b*q x*q y+c*(q y)^2)
    (hF : ∀ i, cornerValue F i = 0)
    (hL : ∀ i, cornerValue (lowEval L) i = 0)
    (hM : ∀ i, cornerValue (lowEval M) i = 0) :
    ∀ x y z, x^2+y^2+z^2=3 →
      F x y z = a*(q x)^2+b*q x*q y+c*(q y)^2+d*H x y z := by
  have hC : ∀ i, cornerValue (cubicEval C) i = 0 := by
    intro i
    have hp : (cubeVertex i).1^2 = 1 ∧ (cubeVertex i).2.1^2 = 1 ∧
        (cubeVertex i).2.2^2 = 1 := by
      fin_cases i <;> norm_num [cubeVertex]
    have h := hreduce (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2
      (by rw [hp.1,hp.2.1,hp.2.2]; norm_num)
    have hf := hF i
    have hH := (H_at_corners i 0 0 0).1
    unfold cornerValue at hf hH ⊢
    simpa [q,hp.1,hp.2.1,hf,hH] using h.symm
  have hlast : cubicEval C 1 1 1 = 0 := by
    have h := hreduce 1 1 1 (by norm_num)
    rw [H_at_omitted,hd] at h
    norm_num [q] at h
    linarith
  have hc := cubicEval_zero C hC hlast
  have hl := lowEval_zero L hL
  have hm := lowEval_zero M hM
  intro x y z hs
  have h := hreduce x y z hs
  rw [hc x y z,hl x y z,hm x y z] at h
  linarith

#print axioms doubleZero_span_from_reduced
end ChenDokovic
