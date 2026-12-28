import OseenActualFiniteCompetitor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Set
noncomputable section
namespace OseenRecovery

theorem nonneg_from_deriv (f f' : ℝ→ℝ) (h0:f 0=0)
    (hd:∀ x,HasDerivAt f (f' x) x) (hn:∀ x∈Icc (0:ℝ) 1,0≤f' x)
    (x : ℝ) (hx: x∈Icc (0:ℝ) 1) : 0≤f x := by
  have hmo : MonotoneOn f (Icc (0:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun y hy => by
        rw [(hd y).deriv]; exact hn y (interior_subset hy))
  have h := hmo (by norm_num : (0:ℝ)∈Icc 0 1) hx hx.1
  simpa [h0] using h

theorem boundedPowerPrimitive (f f' : ℝ→ℝ) (n : ℕ) (C : ℝ)
    (h0:f 0=0) (hd:∀ x,HasDerivAt f (f' x) x)
    (hn:∀ x∈Icc (0:ℝ) 1,0≤f' x ∧ f' x≤C*x^n)
    (x : ℝ) (hx: x∈Icc (0:ℝ) 1) :
    0≤f x ∧ f x≤C*x^(n+1)/(n+1:ℕ) := by
  have hnn : (n+1:ℝ) ≠ 0 := by positivity
  let g := fun y : ℝ => C*y^(n+1)/(n+1:ℕ)-f y
  have hgd (y : ℝ) : HasDerivAt g (C*y^n-f' y) y := by
    have hh := (((hasDerivAt_id y).pow (n+1)).const_mul C).div_const ((n+1:ℕ):ℝ)
    convert hh.sub (hd y) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,id_eq,mul_one]
    field_simp [hnn]
    <;> ring
  have hg0 : g 0=0 := by simp [g,h0]
  have h := nonneg_from_deriv g _ hg0 hgd (fun y hy => sub_nonneg.mpr (hn y hy).2) x hx
  exact ⟨nonneg_from_deriv f f' h0 hd (fun y hy => (hn y hy).1) x hx,sub_nonneg.mp h⟩

-- Alternating sine/cosine Taylor estimates by bounded derivatives on [0,1].
def s1 (x : ℝ) := x-Real.sin x
def c2 (x : ℝ) := Real.cos x-1+x^2/2
def s3 (x : ℝ) := Real.sin x-x+x^3/6
def c4 (x : ℝ) := 1-x^2/2+x^4/24-Real.cos x
def s5 (x : ℝ) := x-x^3/6+x^5/120-Real.sin x

theorem s1_bounds (x : ℝ) (hx:x∈Icc (0:ℝ) 1) : 0≤s1 x ∧ s1 x≤x^3/6 := by
  have hd (y:ℝ) : HasDerivAt s1 (1-Real.cos y) y := (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)
  have h := boundedPowerPrimitive s1 (fun y => 1-Real.cos y) 2 (1/2) (by simp [s1]) hd
    (fun y hy => ⟨sub_nonneg.mpr (Real.cos_le_one _),by linarith only [Real.one_sub_sq_div_two_le_cos (x:=y)]⟩) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

theorem c2_bounds (x : ℝ) (hx:x∈Icc (0:ℝ) 1) : 0≤c2 x ∧ c2 x≤x^4/24 := by
  have hd (y:ℝ) : HasDerivAt c2 (s1 y) y := by
    convert ((Real.hasDerivAt_cos y).sub_const 1).add (((hasDerivAt_id y).pow 2).div_const 2) using 1
    unfold s1; simp; ring
  have h := boundedPowerPrimitive c2 s1 3 (1/6) (by simp [c2]) hd
    (fun y hy => by simpa [div_eq_mul_inv,mul_comm] using s1_bounds y hy) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

theorem s3_bounds (x : ℝ) (hx:x∈Icc (0:ℝ) 1) : 0≤s3 x ∧ s3 x≤x^5/120 := by
  have hd (y:ℝ) : HasDerivAt s3 (c2 y) y := by
    convert ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add (((hasDerivAt_id y).pow 3).div_const 6) using 1
    unfold c2; simp; ring
  have h := boundedPowerPrimitive s3 c2 4 (1/24) (by simp [s3]) hd
    (fun y hy => by simpa [div_eq_mul_inv,mul_comm] using c2_bounds y hy) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

theorem c4_bounds (x : ℝ) (hx:x∈Icc (0:ℝ) 1) : 0≤c4 x ∧ c4 x≤x^6/720 := by
  have hd (y:ℝ) : HasDerivAt c4 (s3 y) y := by
    convert ((((hasDerivAt_const y (1:ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)) using 1
    unfold s3; simp; ring
  have h := boundedPowerPrimitive c4 s3 5 (1/120) (by simp [c4]) hd
    (fun y hy => by simpa [div_eq_mul_inv,mul_comm] using s3_bounds y hy) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

theorem s5_bounds (x : ℝ) (hx:x∈Icc (0:ℝ) 1) : 0≤s5 x ∧ s5 x≤x^7/5040 := by
  have hd (y:ℝ) : HasDerivAt s5 (c4 y) y := by
    convert ((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
      (((hasDerivAt_id y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)) using 1
    unfold c4; simp; ring
  have h := boundedPowerPrimitive s5 c4 6 (1/720) (by simp [s5]) hd
    (fun y hy => by simpa [div_eq_mul_inv,mul_comm] using c4_bounds y hy) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

def middleSerr (x : ℝ) := 2*Real.cos x+x/2*Real.sin x-2+x^2/2
def middleSerr1 (x : ℝ) := -(3/2)*Real.sin x+x/2*Real.cos x+x
def middleSerr2 (x : ℝ) := 1-Real.cos x-x/2*Real.sin x
def middleSerr3 (x : ℝ) := (Real.sin x-x*Real.cos x)/2

theorem middleSerr_bounds_nonneg (x : ℝ) (hx:x∈Icc (0:ℝ) 1) :
    0≤middleSerr x ∧ middleSerr x≤x^6/720 := by
  have hsin (y:ℝ) (hy:y∈Icc (0:ℝ) 1) : 0≤Real.sin y ∧ Real.sin y≤y := by
    have h := s1_bounds y hy
    have hy3 : y^3≤y := by nlinarith only [mul_nonneg hy.1 (mul_nonneg (sub_nonneg.mpr hy.2) (by linarith only [hy.1] : 0≤y+1))]
    constructor <;> unfold s1 at h <;> linarith only [h.1,h.2,hy3,hy.1]
  have h3d (y:ℝ) : HasDerivAt middleSerr3 (y/2*Real.sin y) y := by
    convert ((Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))).div_const 2 using 1
    simp; ring
  have h3 (y:ℝ) (hy:y∈Icc (0:ℝ) 1) : 0≤middleSerr3 y ∧ middleSerr3 y≤y^3/6 := by
    have h := boundedPowerPrimitive middleSerr3 (fun z=>z/2*Real.sin z) 2 (1/2) (by simp [middleSerr3]) h3d
      (fun z hz => ⟨mul_nonneg (div_nonneg hz.1 (by norm_num)) (hsin z hz).1, by nlinarith only [mul_le_mul_of_nonneg_left (hsin z hz).2 hz.1]⟩) y hy
    constructor
    · exact h.1
    · norm_num at h; linarith only [h.2]
  have h2d (y:ℝ) : HasDerivAt middleSerr2 (middleSerr3 y) y := by
    convert (((hasDerivAt_const y (1:ℝ)).sub (Real.hasDerivAt_cos y)).sub
      (((hasDerivAt_id y).div_const 2).mul (Real.hasDerivAt_sin y))) using 1
    unfold middleSerr3; simp; ring
  have h2 (y:ℝ) (hy:y∈Icc (0:ℝ) 1) : 0≤middleSerr2 y ∧ middleSerr2 y≤y^4/24 := by
    have h := boundedPowerPrimitive middleSerr2 middleSerr3 3 (1/6) (by simp [middleSerr2]) h2d
      (fun z hz => by simpa [div_eq_mul_inv,mul_comm] using h3 z hz) y hy
    constructor
    · exact h.1
    · norm_num at h; linarith only [h.2]
  have h1d (y:ℝ) : HasDerivAt middleSerr1 (middleSerr2 y) y := by
    convert ((((Real.hasDerivAt_sin y).const_mul (-(3/2:ℝ))).add
      (((hasDerivAt_id y).div_const 2).mul (Real.hasDerivAt_cos y))).add (hasDerivAt_id y)) using 1
    unfold middleSerr2; simp; ring
  have h1 (y:ℝ) (hy:y∈Icc (0:ℝ) 1) : 0≤middleSerr1 y ∧ middleSerr1 y≤y^5/120 := by
    have h := boundedPowerPrimitive middleSerr1 middleSerr2 4 (1/24) (by simp [middleSerr1]) h1d
      (fun z hz => by simpa [div_eq_mul_inv,mul_comm] using h2 z hz) y hy
    constructor
    · exact h.1
    · norm_num at h; linarith only [h.2]
  have h0d (y:ℝ) : HasDerivAt middleSerr (middleSerr1 y) y := by
    convert (((((Real.hasDerivAt_cos y).const_mul 2).add (((hasDerivAt_id y).div_const 2).mul (Real.hasDerivAt_sin y))).sub_const 2).add
      (((hasDerivAt_id y).pow 2).div_const 2)) using 1
    unfold middleSerr1; simp; ring
  have h := boundedPowerPrimitive middleSerr middleSerr1 5 (1/120) (by norm_num [middleSerr]) h0d
    (fun z hz => by simpa [div_eq_mul_inv,mul_comm] using h1 z hz) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

def middleVerr (x : ℝ) := x/2+x^3/12-Real.sin x+x/2*Real.cos x
def middleVerr1 (x : ℝ) := 1/2+x^2/4-(1/2)*Real.cos x-x/2*Real.sin x

theorem middleVerr_bounds_nonneg (x : ℝ) (hx:x∈Icc (0:ℝ) 1) :
    0≤middleVerr x ∧ middleVerr x≤x^5/80 := by
  have h1d (y:ℝ) : HasDerivAt middleVerr1 (y/2*(1-Real.cos y)) y := by
    convert (((((hasDerivAt_const y (1/2:ℝ)).add (((hasDerivAt_id y).pow 2).div_const 4)).sub
      ((Real.hasDerivAt_cos y).const_mul (1/2:ℝ))).sub (((hasDerivAt_id y).div_const 2).mul (Real.hasDerivAt_sin y)))) using 1
    simp; ring
  have h1 (y:ℝ) (hy:y∈Icc (0:ℝ) 1) : 0≤middleVerr1 y ∧ middleVerr1 y≤y^4/16 := by
    have h := boundedPowerPrimitive middleVerr1 (fun z=>z/2*(1-Real.cos z)) 3 (1/4) (by norm_num [middleVerr1])
      h1d (fun z hz => ⟨mul_nonneg (div_nonneg hz.1 (by norm_num)) (sub_nonneg.mpr (Real.cos_le_one z)), by
        have hh := mul_le_mul_of_nonneg_left (show 1-Real.cos z≤z^2/2 by linarith only [Real.one_sub_sq_div_two_le_cos (x:=z)]) (div_nonneg hz.1 (by norm_num : (0:ℝ)≤2))
        nlinarith only [hh]⟩) y hy
    constructor
    · exact h.1
    · norm_num at h; linarith only [h.2]
  have h0d (y:ℝ) : HasDerivAt middleVerr (middleVerr1 y) y := by
    convert (((((hasDerivAt_id y).div_const 2).add (((hasDerivAt_id y).pow 3).div_const 12)).sub
      (Real.hasDerivAt_sin y)).add (((hasDerivAt_id y).div_const 2).mul (Real.hasDerivAt_cos y))) using 1
    unfold middleVerr1; simp; ring
  have h := boundedPowerPrimitive middleVerr middleVerr1 4 (1/16) (by norm_num [middleVerr]) h0d
    (fun z hz => by simpa [div_eq_mul_inv,mul_comm] using h1 z hz) x hx
  constructor
  · exact h.1
  · norm_num at h; linarith only [h.2]

#print axioms c4_bounds
#print axioms s5_bounds
#print axioms middleSerr_bounds_nonneg
#print axioms middleVerr_bounds_nonneg
end OseenRecovery
