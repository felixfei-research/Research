import WassersteinVoronoiMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace WQuad
noncomputable section

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
variable {S : Submodule ℝ A} (Λ : AddSubgroup S)
variable [MeasurableSpace S] [BorelSpace S] [BorelSpace (S ⧸ Λ)]

def cellPhase (w : A) : S ⧸ Λ := QuotientAddGroup.mk (S.orthogonalProjection w)

lemma phase_measurable : Measurable (cellPhase Λ) :=
  QuotientAddGroup.continuous_mk.measurable.comp S.orthogonalProjection.continuous.measurable

lemma phase_sub (x v : A) : cellPhase Λ (x-v)=cellPhase Λ x-cellPhase Λ v := by
  exact (QuotientAddGroup.mk' Λ).map_sub _ _ |>.symm ▸ by
    unfold cellPhase
    rw [map_sub]
    rfl

lemma phase_norm_le (x : A) : ‖cellPhase Λ x‖≤‖x‖ :=
  QuotientAddGroup.norm_mk_le_norm.trans (S.norm_orthogonalProjection_apply_le x)

lemma quadratic_translation {ν : Measure A} [IsProbabilityMeasure ν] {v : A}
    (hid : Integrable (fun x : A => x) ν) (h₂ : Integrable (fun x : A => ‖x‖^2) ν)
    (hm : (∫ x,x ∂ν)=v) :
    (∫ x, ‖x-v‖^2 ∂ν)=(∫ x, ‖x‖^2 ∂ν)-‖v‖^2 := by
  let L : A →L[ℝ] ℝ := (innerSL ℝ v)
  have hin' : Integrable (fun x : A => L x) ν := L.integrable_comp hid
  have hin : Integrable (fun x : A => ⟪x,v⟫) ν := by
    simpa [L,real_inner_comm v] using hin'
  have hi : (∫ x, ⟪x,v⟫ ∂ν)=‖v‖^2 := by
    simpa [L,real_inner_comm v, hm,real_inner_self_eq_norm_sq] using L.integral_comp_comm hid
  simp_rw [norm_sub_sq_real]
  have hdiff : Integrable (fun x : A => ‖x‖^2-2*⟪x,v⟫) ν := h₂.sub (hin.const_mul 2)
  rw [integral_add hdiff (integrable_const _),
    integral_sub h₂ (hin.const_mul 2),integral_const_mul,hi]
  simp
  ring

lemma translated_phase_law {μ : Measure (S ⧸ Λ)} [μ.IsAddLeftInvariant]
    {ν : Measure A} (v : A) (h : Measure.map (cellPhase Λ) ν=μ) :
    Measure.map (fun x => cellPhase Λ (x-v)) ν=μ := by
  have he : (fun x => cellPhase Λ (x-v)) =
      (fun z => -cellPhase Λ v+z) ∘ cellPhase Λ := by
    funext x
    rw [phase_sub]
    simp [sub_eq_add_neg,add_comm]
  have ha : Measurable (fun z : S ⧸ Λ => -cellPhase Λ v + z) := measurable_const.add measurable_id
  rw [he,←Measure.map_map ha (phase_measurable Λ),h]
  exact (measurePreserving_add_left μ (-cellPhase Λ v)).map_eq
end
end WQuad
