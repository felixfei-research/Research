import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace SphericalFH

def radiusSq (z : ℂ) : ℝ := ‖z‖^2
def base (N : ℕ) (z : ℂ) : ℝ := 1 + radiusSq z / N
def cap (N : ℕ) (z : ℂ) : ℝ := max (radiusSq z) (base N z)
def chargeSum {ι : Type*} [Fintype ι] (γ : ι → ℝ) : ℝ := (∑ i, γ i) / 2
def capWeight (N : ℕ) (a : ℝ) (z : ℂ) : ℝ :=
  base N z ^ (-(N:ℝ)-1+a) * cap N z ^ (-a)
def multiWeight {ι : Type*} [Fintype ι] (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) (z : ℂ) : ℝ :=
  base N z ^ (-(N:ℝ)-1+chargeSum γ) / ∏ i, ‖z-c i‖ ^ γ i
def modifier {ι : Type*} [Fintype ι] (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) (z : ℂ) : ℝ :=
  cap N z ^ chargeSum γ / ∏ i, ‖z-c i‖ ^ γ i

theorem micro_weight_ratio {ι : Type*} [Fintype ι]
    (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) (z : ℂ) :
    capWeight N (chargeSum γ) z * modifier N γ c z = multiWeight N γ c z := by
  have hbase : 0 < base N z := by unfold base radiusSq; positivity
  have hc : 0 < cap N z := hbase.trans_le (le_max_right _ _)
  unfold capWeight modifier multiWeight
  rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hc]
  simp

def chordSquare (z c : ℂ) : ℝ := radiusSq (z-c) / ((1+radiusSq z)*(1+radiusSq c))
def insertion (γ : ℝ) (z c : ℂ) : ℝ :=
  Real.exp (-γ/2) * chordSquare z c ^ (-γ/2)

theorem finite_product_rpow_add {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (v : ι → ℝ) : (∏ i ∈ s, x ^ v i) = x ^ (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi IH => simp [Finset.prod_insert,Finset.sum_insert,hi,IH,Real.rpow_add hx]

theorem one_insertion_geometry (γ : ℝ) (z c : ℂ) :
    insertion γ z c =
       Real.exp (-γ/2) *
       ((1+radiusSq z)^(γ/2) * (1+radiusSq c)^(γ/2) * ‖z-c‖^(-γ)) := by
  have hz : 0 < 1+radiusSq z := by unfold radiusSq; positivity
  have hc : 0 < 1+radiusSq c := by unfold radiusSq; positivity
  unfold insertion chordSquare radiusSq
  unfold radiusSq at hz hc
  congr 1
  rw [Real.div_rpow (sq_nonneg _) (by positivity), Real.mul_rpow (le_of_lt hz) (le_of_lt hc)]
  rw [show (‖z-c‖^2:ℝ) = ‖z-c‖ ^ (2:ℝ) by norm_num]
  rw [← Real.rpow_mul (norm_nonneg _), show (2:ℝ)*(-γ/2) = -γ by ring]
  rw [show -γ/2 = -(γ/2) by ring, Real.rpow_neg hz.le, Real.rpow_neg hc.le]
  rw [← mul_inv,div_inv_eq_mul]
  ring

#print axioms micro_weight_ratio
#print axioms one_insertion_geometry
end SphericalFH
end

noncomputable section
namespace SphericalFH

def stereoXYZ (z : ℂ) : ℝ × ℝ × ℝ :=
  (2*z.re/(1+radiusSq z), 2*z.im/(1+radiusSq z), (radiusSq z-1)/(1+radiusSq z))

def chordQuarter (p q : ℝ × ℝ × ℝ) : ℝ :=
  ((p.1-q.1)^2+(p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2)/4

theorem actual_stereo_chord_quarter (z c : ℂ) :
    chordQuarter (stereoXYZ z) (stereoXYZ c) = chordSquare z c := by
  have hs (p : ℂ) : radiusSq p = p.re^2+p.im^2 := by
    rw [radiusSq,Complex.sq_norm,Complex.normSq_apply]
    ring
  unfold chordQuarter stereoXYZ chordSquare
  simp only [hs,Complex.sub_re,Complex.sub_im]
  have a : 1 + z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  have b : 1 + c.re ^ 2 + c.im ^ 2 ≠ 0 := by positivity
  have aa : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := by positivity
  have bb : 1 + (c.re ^ 2 + c.im ^ 2) ≠ 0 := by positivity
  field_simp [a,b,aa,bb]
  ring

def zoomOut (N : ℕ) (z : ℂ) := z / Complex.ofReal (Real.sqrt N)

theorem zoom_radius (N : ℕ) (hn : 0 < N) (z : ℂ) :
    radiusSq (zoomOut N z) = radiusSq z / N := by
  unfold radiusSq zoomOut
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]

theorem zoom_chord (N : ℕ) (hn : 0 < N) (z c : ℂ) :
    chordSquare (zoomOut N z) (zoomOut N c) =
      (radiusSq (z-c) / N) / (base N z * base N c) := by
  unfold chordSquare base
  rw [show zoomOut N z - zoomOut N c = zoomOut N (z-c) by unfold zoomOut; ring,
    zoom_radius N hn,zoom_radius N hn,zoom_radius N hn]

def physicalCapFactor (N : ℕ) (a : ℝ) (z : ℂ) :=
  Real.exp (-a) * max (chordSquare (zoomOut N z) 0) ((N:ℝ)⁻¹) ^ (-a)
def microscopicBaseWeight (N : ℕ) (z : ℂ) := base N z ^ (-(N:ℝ)-1)

theorem physical_cap_factor_exact (N : ℕ) (hN : 0 < N) (a : ℝ) (z : ℂ) :
    microscopicBaseWeight N z * physicalCapFactor N a z =
      (Real.exp (-a) * (N:ℝ)^a) * capWeight N a z := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hb : 0 < base N z := by unfold base radiusSq; positivity
  have hNb : 0 < (N:ℝ)*base N z := mul_pos hN' hb
  have hcap : 0 < cap N z := hb.trans_le (le_max_right _ _)
  have hz0 : zoomOut N 0 = 0 := by simp [zoomOut]
  unfold physicalCapFactor microscopicBaseWeight capWeight
  rw [← hz0,zoom_chord N hN]
  have hb0 : base N 0 = 1 := by simp [base,radiusSq]
  rw [sub_zero,hb0,mul_one,div_div]
  have heq : max (radiusSq z / ((N:ℝ)*base N z)) (N:ℝ)⁻¹ =
      cap N z / ((N:ℝ)*base N z) := by
    unfold cap
    simp only [div_eq_mul_inv]
    rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr hNb.le)]
    congr 1
    field_simp [hN'.ne',hb.ne']
  rw [heq,Real.div_rpow hcap.le hNb.le,Real.rpow_neg hNb.le,div_inv_eq_mul,
    Real.mul_rpow hN'.le hb.le,Real.rpow_add hb]
  ring

#print axioms actual_stereo_chord_quarter
#print axioms physical_cap_factor_exact
end SphericalFH
end

noncomputable section
namespace SphericalFH
open scoped BigOperators

theorem zoom_insertion (N : ℕ) (hN : 0 < N) (γ : ℝ) (z c : ℂ) :
    insertion γ (zoomOut N z) (zoomOut N c) =
      (Real.exp (-γ/2) * (N:ℝ)^(γ/2)) *
      (base N z^(γ/2) * base N c^(γ/2) * (‖z-c‖^γ)⁻¹) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hN'
  rw [one_insertion_geometry]
  rw [zoom_radius N hN,zoom_radius N hN]
  rw [show zoomOut N z - zoomOut N c = zoomOut N (z-c) by unfold zoomOut; ring]
  unfold zoomOut base
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
    Real.div_rpow (norm_nonneg _) hn.le, Real.rpow_neg (norm_nonneg _),
    Real.rpow_neg hn.le,div_inv_eq_mul,Real.sqrt_eq_rpow,← Real.rpow_mul hN'.le]
  rw [show (1/2:ℝ)*γ = γ/2 by ring]
  ring

def locationPrefactor {ι : Type*} [Fintype ι] (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) : ℝ :=
  ∏ i, base N (c i) ^ (γ i/2)

theorem full_insertion_weight {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) (z : ℂ) :
    microscopicBaseWeight N z * (∏ i, insertion (γ i) (zoomOut N z) (zoomOut N (c i))) =
      (Real.exp (-chargeSum γ) * (N:ℝ)^(chargeSum γ)) *
       locationPrefactor N γ c * multiWeight N γ c z := by
  classical
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hb : 0 < base N z := by unfold base radiusSq; positivity
  have ht : (∑ i, γ i/2) = chargeSum γ := by
    unfold chargeSum; rw [Finset.sum_div]
  have he : (∑ i, -γ i/2) = -chargeSum γ := by
    simp_rw [neg_div]; rw [Finset.sum_neg_distrib,ht]
  simp_rw [zoom_insertion N hN, Finset.prod_mul_distrib,
    ← Real.exp_sum, he, finite_product_rpow_add _ hN', finite_product_rpow_add _ hb, ht,
    Finset.prod_inv_distrib]
  unfold microscopicBaseWeight locationPrefactor multiWeight
  rw [Real.rpow_add hb]
  ring

#print axioms zoom_insertion
#print axioms full_insertion_weight
end SphericalFH
end
