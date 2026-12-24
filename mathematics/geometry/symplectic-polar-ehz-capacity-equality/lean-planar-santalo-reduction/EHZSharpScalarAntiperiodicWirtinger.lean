import EHZPlanarSantaloAntiperiodicPhase
import EHZScalarPiconeSharpDirichletLimit
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Set MeasureTheory Filter

namespace EHZQuarterTurn

private theorem global_half_period_identity
    {F : ℝ → ℝ} (hAnti : ∀ t, F (t + Real.pi) = -F t)
    {c : ℝ} (hI : ∀ t ∈ Icc 0 Real.pi, F t = c * Real.sin t) :
    ∀ t, F t = c * Real.sin t := by
  let r : ℝ → ℝ := fun t => F t - c * Real.sin t
  have hzero (t : ℝ) (ht : t ∈ Icc 0 Real.pi) : r t = 0 := by
    dsimp [r]
    rw [hI t ht, sub_self]
  have hrAnti (t : ℝ) : r (t + Real.pi) = -r t := by
    dsimp only [r]
    rw [hAnti t, Real.sin_add_pi]
    ring
  have hrPer : Function.Periodic r (2 * Real.pi) := by
    intro t
    have e : t + 2 * Real.pi = (t + Real.pi) + Real.pi := by ring
    rw [e, hrAnti, hrAnti, neg_neg]
  intro t
  obtain ⟨u, hu, hre⟩ := hrPer.exists_mem_Ico₀ (by positivity : 0 < 2 * Real.pi) t
  have hr0 : r u = 0 := by
    by_cases h : u ≤ Real.pi
    · exact hzero u ⟨hu.1, h⟩
    · have hu' : u - Real.pi ∈ Icc 0 Real.pi :=
        ⟨sub_nonneg.mpr (le_of_not_ge h), by linarith only [hu.2]⟩
      calc
        r u = r ((u - Real.pi) + Real.pi) := by rw [sub_add_cancel]
        _ = -r (u - Real.pi) := hrAnti _
        _ = 0 := by rw [hzero _ hu', neg_zero]
  exact sub_eq_zero.mp (hre.trans hr0)

/-- Actual scalar input required by the nonsmooth planar phase proof.
The IVT chooses a true zero. Antiperiodicity moves both integrals without
changing their values, and equality is global for the original function.
This theorem has no imported Wirtinger premise. -/
theorem sharp_scalar_antiperiodic_wirtinger : SharpScalarAntiperiodicWirtinger := by
  intro f g hf hAnti _hgm _hgb hfd
  obtain ⟨L, hLip⟩ := hf
  have hP0 : f Real.pi = -f 0 := by simpa only [zero_add] using hAnti 0
  have hlo : (0 : ℝ) ∈ uIcc (f 0) (f Real.pi) := by
    rw [hP0]
    change min (f 0) (-f 0) ≤ 0 ∧ 0 ≤ max (f 0) (-f 0)
    by_cases h : 0 ≤ f 0
    · exact ⟨(min_le_right _ _).trans (neg_nonpos.mpr h), h.trans (le_max_left _ _)⟩
    · have h' : f 0 ≤ 0 := le_of_not_ge h
      exact ⟨(min_le_left _ _).trans h', (neg_nonneg.mpr h').trans (le_max_right _ _)⟩
  obtain ⟨r, _hr, hr0⟩ :=
    intermediate_value_uIcc
      (hLip.continuous.continuousOn : ContinuousOn f (uIcc 0 Real.pi)) hlo
  let F : ℝ → ℝ := fun t => f (t + r)
  let G := deriv F
  have hFLip : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    calc
      dist (F x) (F y) ≤ L * dist (x + r) (y + r) := hLip.dist_le_mul _ _
      _ = _ := by simp only [Real.dist_eq, add_sub_add_right_eq_sub]
  have hFA (t : ℝ) : F (t + Real.pi) = -F t := by
    change f ((t + Real.pi) + r) = -f (t + r)
    have he : (t + Real.pi) + r = (t + r) + Real.pi := by ring
    rw [he, hAnti (t + r)]
  have hF0 : F 0 = 0 := by simpa only [F, zero_add] using hr0
  have hFπ : F Real.pi = 0 := by
    simpa only [zero_add, hF0, neg_zero] using hFA 0
  have hGm : Measurable G := measurable_deriv F
  have hGb (t : ℝ) : |G t| ≤ (L : ℝ) := by
    simpa only [G, Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := t) hFLip)
  have hGd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (G t) t := by
    have hp := measurePreserving_add_right (volume : Measure ℝ) r
    have hmap : ∀ᵐ t ∂Measure.map (fun x : ℝ => x+r) volume, HasDerivAt f (g t) t := by
      rwa [hp.map_eq]
    have hs := ae_of_ae_map hp.measurable.aemeasurable hmap
    filter_upwards [hs] with t ht
    have hh : HasDerivAt F (g (t+r)) t := by
      simpa only [F, Function.comp_def, mul_one] using ht.comp t ((hasDerivAt_id t).add_const r)
    change HasDerivAt F (deriv F t) t
    rw [hh.deriv]
    exact hh
  obtain ⟨hV, hEq⟩ := lipschitz_dirichlet_sharp_wirtinger_pi F G L L
    hFLip hF0 hFπ hGm hGb hGd
  have hVper : Function.Periodic (fun t => f t ^ 2) Real.pi := by
    intro t
    change f (t + Real.pi) ^ 2 = f t ^ 2
    rw [hAnti t, neg_sq]
  have hdrr (t : ℝ) : deriv f (t + Real.pi) = -deriv f t := by
    have hfn : (fun z : ℝ => f (z + Real.pi)) = -f := funext hAnti
    rw [← deriv_comp_add_const f Real.pi t, hfn, deriv.neg]
  have hEper : Function.Periodic (fun t => deriv f t ^ 2) Real.pi := by
    intro t
    change deriv f (t + Real.pi) ^ 2 = deriv f t ^ 2
    rw [hdrr t, neg_sq]
  have hVshift : (∫ t in (0 : ℝ)..Real.pi, F t ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, f t ^ 2 := by
    change (∫ t in (0 : ℝ)..Real.pi, (fun z => f z ^ 2) (t + r)) = _
    rw [intervalIntegral.integral_comp_add_right (fun z : ℝ => f z ^ 2) r, zero_add, add_comm Real.pi r]
    simpa only [zero_add] using hVper.intervalIntegral_add_eq r 0
  have hGshift : (∫ t in (0 : ℝ)..Real.pi, G t ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, deriv f t ^ 2 := by
    simp only [G, F, deriv_comp_add_const]
    change (∫ t in (0 : ℝ)..Real.pi, (fun z => deriv f z ^ 2) (t + r)) = _
    rw [intervalIntegral.integral_comp_add_right (fun z : ℝ => deriv f z ^ 2) r, zero_add, add_comm Real.pi r]
    simpa only [zero_add] using hEper.intervalIntegral_add_eq r 0
  have hErep : (∫ t in (0 : ℝ)..Real.pi, deriv f t ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, g t ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfd] with t ht
    intro _
    rw [ht.deriv]
  have hEshift := hGshift.trans hErep
  refine ⟨hVshift.symm.le.trans (hV.trans_eq hEshift), fun he => ?_⟩
  have heShift : (∫ t in (0 : ℝ)..Real.pi, F t ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, G t ^ 2 :=
    (hVshift.trans he).trans hEshift.symm
  obtain ⟨c, hc⟩ := hEq heShift
  have hall := global_half_period_identity hFA hc
  refine ⟨-c * Real.sin r, c * Real.cos r, fun t => ?_⟩
  have hf' : F (t - r) = f t := by
    dsimp [F]
    rw [sub_add_cancel]
  rw [← hf', hall (t - r), Real.sin_sub]
  ring

#print axioms sharp_scalar_antiperiodic_wirtinger

end EHZQuarterTurn
