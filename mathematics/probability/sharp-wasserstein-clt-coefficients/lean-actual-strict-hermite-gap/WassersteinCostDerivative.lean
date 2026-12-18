import WassersteinPhysicalJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def affineCost (p x y u v b : ℝ) :=
  ((x+b*u)^2+(y+b*v)^2) ^ (p/2)

theorem affineCost_hasDerivAt (p x y u v b : ℝ) (hp : 2<p) :
    HasDerivAt (affineCost p x y u v)
      (p * (((x+b*u)^2+(y+b*v)^2) ^ (p/2-1)) *
        ((x+b*u)*u+(y+b*v)*v)) b := by
  have hu : HasDerivAt (fun t : ℝ => x+t*u) u b := by
    simpa using (((hasDerivAt_id b).mul_const u).const_add x)
  have hv : HasDerivAt (fun t : ℝ => y+t*v) v b := by
    simpa using (((hasDerivAt_id b).mul_const v).const_add y)
  have h := (hu.pow 2).add (hv.pow 2)
  have h' := h.rpow_const (by right; linarith : (x+b*u)^2+(y+b*v)^2 ≠ 0 ∨ 1 ≤ p/2)
  convert h' using 1
  simp only [Pi.add_apply,Pi.pow_apply]
  push_cast
  ring

def affineCostD (p x y u v b : ℝ) :=
  p * (((x+b*u)^2+(y+b*v)^2) ^ (p/2-1)) *
    ((x+b*u)*u+(y+b*v)*v)

theorem integrated_affineCost {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ℝ) (hp : 2<p) (X Y U V : α→ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) (hV : Measurable V)
    (hI : Integrable (fun z => affineCost p (X z) (Y z) (U z) (V z) 0) μ)
    (M : ℝ) (hM : 0≤M)
    (hbd : ∀ z, (U z=0 ∧ V z=0) ∨
      (|X z|≤M ∧ |Y z|≤M ∧ |U z|≤M ∧ |V z|≤M)) :
    HasDerivAt (fun b => ∫ z, affineCost p (X z) (Y z) (U z) (V z) b ∂μ)
      (∫ z, affineCostD p (X z) (Y z) (U z) (V z) 0 ∂μ) 0 := by
  let C := p * ((8*M^2)^(p/2-1)) * (4*M^2)
  have hp' : 0≤p/2-1 := by linarith
  have hC : 0≤C := by dsimp [C]; positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) (μ := μ) (x₀ := (0:ℝ)) (bound := fun _ => C) (F := fun b z => affineCost p (X z) (Y z) (U z) (V z) b) (F' := fun b z => affineCostD p (X z) (Y z) (U z) (V z) b) zero_lt_one
    (.of_forall fun b => ?_) hI ?_ ?_ (integrable_const C) ?_).2
  · exact (show Measurable (fun z => affineCost p (X z) (Y z) (U z) (V z) b) by
        unfold affineCost; fun_prop).aestronglyMeasurable
  · exact (show Measurable (fun z => affineCostD p (X z) (Y z) (U z) (V z) 0) by
        unfold affineCostD; fun_prop).aestronglyMeasurable
  · filter_upwards [] with z b hb
    obtain ⟨hU0,hV0⟩ | ⟨hXb,hYb,hUb,hVb⟩ := hbd z
    · simpa [affineCostD,hU0,hV0] using hC
    have hb' : |b|≤1 := by
      have H := Metric.mem_ball.mp hb
      rw [Real.dist_eq,sub_zero] at H
      exact H.le
    have hL {x u : ℝ} (hx : |x|≤M) (hu : |u|≤M) : |x+b*u| ≤ 2*M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have hm : |b| * |u| ≤ M := (mul_le_mul hb' hu (abs_nonneg u) zero_le_one).trans_eq (one_mul M)
      linarith
    have h1 := hL hXb hUb
    have h2 := hL hYb hVb
    have hQ : (X z+b*U z)^2+(Y z+b*V z)^2 ≤ 8*M^2 := by
      have S {x : ℝ} (h : |x|≤2*M) : x^2≤4*M^2 := by
        have R := mul_le_mul h h (abs_nonneg x) (by positivity : 0≤2*M)
        rw [abs_mul_abs_self] at R
        nlinarith
      linarith [S h1,S h2]
    have hP : |(X z+b*U z)*U z+(Y z+b*V z)*V z|≤4*M^2 := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      have A := mul_le_mul h1 hUb (abs_nonneg (U z)) (by positivity : 0≤2*M)
      have B := mul_le_mul h2 hVb (abs_nonneg (V z)) (by positivity : 0≤2*M)
      linarith
    have HQ0 : 0 ≤ ((X z + b*U z)^2+(Y z+b*V z)^2)^(p/2-1) := Real.rpow_nonneg (by positivity) _
    simp only [affineCostD, Real.norm_eq_abs,abs_mul, abs_of_nonneg (show 0≤p by linarith), abs_of_nonneg HQ0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hQ hp') (by linarith)) hP (abs_nonneg _) (by positivity)
  · exact .of_forall fun z b _ => affineCost_hasDerivAt p (X z) (Y z) (U z) (V z) b hp

end HermiteGap

namespace HermiteGap
open Set Filter
open scoped Topology

theorem positive_decrease_of_negative_deriv {J : ℝ→ℝ} {D : ℝ} (hJ : HasDerivAt J D 0)
    (hD : D<0) : ∃ b>0, J b < J 0 := by
  have E := (derivativeSlope_tendsto hJ).eventually (gt_mem_nhds hD)
  have E' : ∀ᶠ b in 𝓝[>] (0:ℝ), derivativeSlope J 0 D b < 0 :=
    E.filter_mono nhdsWithin_le_nhds
  have K : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), b>0 := self_mem_nhdsWithin
  obtain ⟨b,hb,hbl⟩ := (K.and E').exists
  simp [derivativeSlope,slope,hb.ne',smul_eq_mul,div_eq_inv_mul] at hbl
  refine ⟨b,hb,sub_neg.mp ?_⟩
  by_contra! H
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hb.le) H)) (by simpa [sub_zero,div_eq_inv_mul] using hbl)
end HermiteGap
