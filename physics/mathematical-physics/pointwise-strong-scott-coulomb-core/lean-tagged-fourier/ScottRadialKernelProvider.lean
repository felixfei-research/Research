import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The original radial bounds from RadialFourierIntegral.lean, with a
    narrowed dependency import list; no mathematical changes. -/


open Set MeasureTheory
open scoped BigOperators

namespace ScottTagged

noncomputable section

/-- Exact elementary far-tail integral used by the three-dimensional
Fourier estimate. -/
theorem inv_square_tail {L : ℝ} (hL : 0<L) :
    IntegrableOn (fun r : ℝ => 1/r^2) (Ioi L) ∧
      (∫ r in Ioi L, 1/r^2)=1/L := by
  have he : EqOn (fun r : ℝ => r^(-2:ℝ)) (fun r : ℝ => 1/r^2) (Ioi L) := by
    intro r hr
    have hrp : 0≤r := (hL.trans hr).le
    have htwo : r^(2:ℝ)=r^(2:ℕ) := by simpa using Real.rpow_natCast r 2
    change r^(-2:ℝ) = 1/r^2
    rw [Real.rpow_neg hrp,htwo,one_div]
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hL).congr_fun he measurableSet_Ioi
  refine ⟨hi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hL]
  norm_num [Real.rpow_neg_one,one_div]

theorem integral_const_near (L A : ℝ) (hL : 0<L) :
    (∫ _r in Ioc (0:ℝ) L, A)=A*L := by
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  ring

/-- Explicit bounded-near and inverse-square-far integral, with actual
Lebesgue restrictions, not an assumed radial estimate. -/
theorem positive_radial_envelope (f : ℝ→ℝ) (L A B : ℝ)
    (hL : 0<L) (hA : 0≤A) (hB : 0≤B) (hmeas : Measurable f)
    (hn : ∀ r > 0, 0≤f r)
    (hnear : ∀ r∈Ioc 0 L, f r≤A)
    (hfar : ∀ r∈Ioi L, f r≤B/r^2) :
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi 0,f r)≤A*L+B/L := by
  have hci : IntegrableOn (fun _ : ℝ => A) (Ioc 0 L) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hti0 := (inv_square_tail hL).1.const_mul B
  have hti : IntegrableOn (fun r : ℝ=>B/r^2) (Ioi L) := by
    have he : (fun r : ℝ => B/r^2) = (fun r : ℝ => B*(1/r^2)) := by
      funext r
      ring
    rw [he]
    exact hti0
  have hfi1 : IntegrableOn f (Ioc 0 L) := by
    apply Integrable.mono' hci hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (hn r hr.1)]
    exact hnear r hr
  have hfi2 : IntegrableOn f (Ioi L) := by
    apply Integrable.mono' hti hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (hn r (hL.trans hr))]
    exact hfar r hr
  have hsplit : Ioc (0:ℝ) L ∪ Ioi L=Ioi 0 := by
    ext r
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hL.trans h
    · intro hr
      rcases le_or_gt r L with hrL|hrL
      · exact Or.inl ⟨hr,hrL⟩
      · exact Or.inr hrL
  have hdis : Disjoint (Ioc (0:ℝ) L) (Ioi L) := by
    apply Set.disjoint_left.mpr
    intro r hr hs
    exact (not_lt_of_ge hr.2) hs
  have htail : (∫ r in Ioi L, B/r^2)=B/L := by
    calc
      _ = ∫ r in Ioi L,B*(1/r^2) := by
        apply integral_congr_ae
        filter_upwards [] with r
        ring
      _ = B*(∫ r in Ioi L,1/r^2) := integral_const_mul _ _
      _ = _ := by rw [(inv_square_tail hL).2]; ring
  constructor
  · rw [← hsplit]
    exact hfi1.union hfi2
  · rw [← hsplit,setIntegral_union hdis measurableSet_Ioi hfi1 hfi2]
    have h1 := setIntegral_mono_on hfi1 hci measurableSet_Ioc hnear
    have h2 := setIntegral_mono_on hfi2 hti measurableSet_Ioi hfar
    rw [integral_const_near L A hL] at h1
    rw [htail] at h2
    linarith only [h1,h2]

def fourierRadial (h r : ℝ) : ℝ :=
  min 4 (r^2*h^2)/(1+r^2)^2

def baseRadial (r : ℝ) : ℝ := 1/(1+r^2)^2

theorem fourier_radial_nonnegative (h r : ℝ) : 0≤r^2*fourierRadial h r := by
  unfold fourierRadial
  exact mul_nonneg (sq_nonneg _) (div_nonneg (le_min (by norm_num)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))

theorem fourier_radial_near_bound (h r : ℝ) :
    r^2*fourierRadial h r≤h^2 := by
  unfold fourierRadial
  rw [← mul_div_assoc]
  have hden : 0<(1+r^2)^2 := by positivity
  apply (div_le_iff₀ hden).2
  have hm := mul_le_mul_of_nonneg_left (min_le_right (4:ℝ) (r^2*h^2)) (sq_nonneg r)
  have hprod := mul_nonneg (sq_nonneg h) (show 0≤1+2*r^2 by positivity)
  nlinarith only [hm,hprod]

theorem fourier_radial_far_bound (h r : ℝ) (hr : 0<r) :
    r^2*fourierRadial h r≤4/r^2 := by
  unfold fourierRadial
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0<(1+r^2)^2) (sq_pos_of_pos hr)).2
  have hm := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (r^2*h^2)) (sq_nonneg r)
  have hm' := mul_le_mul_of_nonneg_right hm (sq_nonneg r)
  nlinarith only [hm',sq_nonneg r]

theorem actual_radial_fourier_bound {h : ℝ} (hh : 0<h) :
    IntegrableOn (fun r=>r^2*fourierRadial h r) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ),r^2*fourierRadial h r)≤5*h := by
  have h := positive_radial_envelope (fun r=>r^2*fourierRadial h r) (1/h) (h^2) 4
    (by positivity) (sq_nonneg _) (by norm_num)
    (by unfold fourierRadial; fun_prop)
    (fun r _=>fourier_radial_nonnegative h r)
    (fun r _=>fourier_radial_near_bound h r)
    (fun r hr=>fourier_radial_far_bound h r ((by positivity : 0<1/h).trans hr))
  refine ⟨h.1,h.2.trans (le_of_eq ?_)⟩
  field_simp [hh.ne'] <;> ring

theorem actual_radial_base_bound :
    IntegrableOn (fun r=>r^2*baseRadial r) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ),r^2*baseRadial r)≤2 := by
  have h := positive_radial_envelope (fun r=>r^2*baseRadial r) 1 1 1
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold baseRadial; fun_prop)
    (fun r _=>by unfold baseRadial; positivity)
    (by
      intro r hr
      change r^2 * (1/(1+r^2)^2) ≤ 1
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<(1+r^2)^2)).2
      nlinarith only [sq_nonneg r,sq_nonneg (r^2)])
    (by
      intro r hr
      change r^2 * (1/(1+r^2)^2) ≤ 1/r^2
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity : 0<(1+r^2)^2)
        (sq_pos_of_pos (zero_lt_one.trans hr))).2
      nlinarith only [sq_nonneg r])
  norm_num at h ⊢
  exact h

end
end ScottTagged

#print axioms ScottTagged.actual_radial_fourier_bound
#print axioms ScottTagged.actual_radial_base_bound
