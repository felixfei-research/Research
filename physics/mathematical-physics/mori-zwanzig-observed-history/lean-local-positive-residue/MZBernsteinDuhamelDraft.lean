import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set MeasureTheory
open scoped Interval Topology

namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 900000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

noncomputable def flow (A : V →L[ℝ] V) (t : ℝ) : V →L[ℝ] V :=
  NormedSpace.exp ℝ (t • A)

theorem flow_zero (A : V →L[ℝ] V) : flow A 0 = 1 := by simp [flow]

theorem flow_add (A : V →L[ℝ] V) (t s : ℝ) :
    flow A (t+s) = flow A t * flow A s := by
  unfold flow
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left t |>.smul_right s)

theorem flow_derivative (A : V →L[ℝ] V) (t : ℝ) :
    HasDerivAt (flow A) (A * flow A t) t := hasDerivAt_exp_smul_const' A t

theorem flow_derivative_right (A : V →L[ℝ] V) (t : ℝ) :
    HasDerivAt (flow A) (flow A t * A) t := hasDerivAt_exp_smul_const A t

theorem flow_continuous (A : V →L[ℝ] V) : Continuous (flow A) :=
  continuous_iff_continuousAt.mpr fun t => (flow_derivative A t).continuousAt

theorem transformed_derivative (A : V →L[ℝ] V) (Y F : ℝ → V) (t : ℝ)
    (hY : HasDerivAt Y (A (Y t)+F t) t) :
    HasDerivAt (fun s => flow A (-s) (Y s)) (flow A (-t) (F t)) t := by
  have hd := (flow_derivative_right A (-t)).scomp t (hasDerivAt_neg t)
  have h := hd.clm_apply hY
  convert h using 1
  simp only [Function.comp_apply,neg_smul,one_smul,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply, map_add]
  abel

/-- Duhamel identity derived directly from the actual differential equation. -/
theorem duhamel (A : V →L[ℝ] V) (Y F : ℝ → V) (t : ℝ) (ht : 0≤t)
    (hY : ∀ s ∈ Icc (0:ℝ) t, HasDerivAt Y (A (Y s)+F s) s)
    (hF : ContinuousOn F (Icc 0 t)) :
    Y t = flow A t (Y 0) + ∫ s in 0..t, flow A (t-s) (F s) := by
  let G := fun s => flow A (-s) (F s)
  have hG : ContinuousOn G (Icc 0 t) :=
    ((flow_continuous A).comp continuous_neg).continuousOn.clm_apply hF
  have hi : IntervalIntegrable G volume 0 t := hG.intervalIntegrable_of_Icc ht
  have hFTC : (∫ s in 0..t,G s)=flow A (-t) (Y t)-Y 0 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => flow A (-s) (Y s))
      (fun s hs => transformed_derivative A Y F s (hY s (by simpa only [uIcc_of_le ht] using hs))) hi
    simpa only [neg_zero,flow_zero,ContinuousLinearMap.one_apply] using hh
  have he : flow A t (flow A (-t) (Y t)) = Y t := by
    rw [←ContinuousLinearMap.mul_apply,←flow_add,add_neg_cancel,flow_zero,ContinuousLinearMap.one_apply]
  have hInt := (flow A t).intervalIntegral_comp_comm hi
  change (∫ s in 0..t,flow A t (G s))=flow A t (∫ s in 0..t,G s) at hInt
  rw [hFTC,map_sub,he] at hInt
  have hc : (∫ s in 0..t,flow A (t-s) (F s)) = ∫ s in 0..t,flow A t (G s) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [G]
    rw [sub_eq_add_neg,flow_add,ContinuousLinearMap.mul_apply]
  rw [hc,hInt]
  abel

/-- The forced state is built using one genuine finite-dimensional generator
when V is finite-dimensional; no convolution identity is an input. -/
noncomputable def forced (A : V →L[ℝ] V) (F : ℝ → V) (v : V) (t : ℝ) : V :=
  flow A t (v + ∫ s in 0..t, flow A (-s) (F s))

theorem forced_solves (A : V →L[ℝ] V) (F : ℝ → V) (hF : Continuous F) (v : V) (t : ℝ) :
    HasDerivAt (forced A F v) (A (forced A F v t)+F t) t := by
  let G := fun s => flow A (-s) (F s)
  have hG : Continuous G := ((flow_continuous A).comp continuous_neg).clm_apply hF
  have hi := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
    (hG.stronglyMeasurable.stronglyMeasurableAtFilter) hG.continuousAt
  have h := (flow_derivative A t).clm_apply (hi.const_add v)
  convert h using 1
  simp only [forced,ContinuousLinearMap.mul_apply]
  dsimp only [G]
  have hCancel : flow A t (flow A (-t) (F t)) = F t := by
    rw [←ContinuousLinearMap.mul_apply,←flow_add,add_neg_cancel,flow_zero,ContinuousLinearMap.one_apply]
  rw [hCancel]

theorem forced_zero (A : V →L[ℝ] V) (F : ℝ → V) (v : V) :
    forced A F v 0 = v := by simp [forced,flow_zero]

#print axioms duhamel
#print axioms forced_solves

end MZResidue.FiniteAuxiliary
