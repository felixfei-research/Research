import BBMAngularCap
import BBMAngularScale
import Mathlib.MeasureTheory.Measure.Prod

open scoped ENNReal NNReal
open Set Filter Topology MeasureTheory
noncomputable section
namespace BBMAngular

def angularCost {X : Type*} [MeasurableSpace X] (σ : Measure X) (U : Set X)
    (p : ℝ) (L : ℝ→ℝ) (Z : X→ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x in U,ENNReal.ofReal (orlicz p L (Z x:ℝ)) ∂σ

theorem critical_cap_path_lower {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (U A : Set X) (hAU : A⊆U)
    (Z : X→ℝ≥0) (hZ : Measurable Z) (p a : ℝ)
    (L : ℝ→ℝ) (hL : ∀ x≥1,0<L x)
    (u m k t v B : ℝ) (hu : 0<u) (huM : u≤m) (hk : 0<k) (ht : 0<t)
    (hv : 0<v) (hB : 0<B)
    (hMon : MonotoneOn (fun x=>orlicz p L x/x) (Ici u))
    (hmean : ENNReal.ofReal (2*m)*σ A ≤ ∫⁻ x in A,(Z x:ℝ≥0∞) ∂σ)
    (hvol : ENNReal.ofReal (v/t^(a*p)) ≤ σ A)
    (horlicz : k^p*t^(a*p)/B ≤ orlicz p L m) :
    ENNReal.ofReal (v*k^p/B) ≤ angularCost σ U p L Z := by
  have hΦ (x : ℝ) (hx : 0≤x) : 0≤orlicz p L x := by
    apply div_nonneg (Real.rpow_nonneg hx _)
    have hh := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hx)
    rw [Real.log_exp] at hh
    exact (hL _ hh).le
  have hcap := cap_integral_lower (σ.restrict A) Z hZ (orlicz p L) hΦ u m hu huM hMon
    (by simpa using hmean)
  rw [Measure.restrict_apply_univ] at hcap
  refine le_trans ?_ (hcap.trans (lintegral_mono' (Measure.restrict_mono hAU le_rfl) le_rfl))
  calc
    ENNReal.ofReal (v*k^p/B) =
        ENNReal.ofReal (k^p*t^(a*p)/B)*ENNReal.ofReal (v/t^(a*p)) := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hh : t^(a*p) ≠0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp
    _ ≤ ENNReal.ofReal (orlicz p L m)*σ A :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal horlicz) hvol

#print axioms critical_cap_path_lower
end BBMAngular
