import MZFeedbackSmoothExistence
import MZFeedbackDomainInitial
import MZFeedbackUnrestrictedHistory

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "E" => (Kᗮ : Type _)

def J : E →ₗᵢ[ℂ] H := Kᗮ.subtypeₗᵢ

theorem J_adj_on_K (x : K) : (J K).toContinuousLinearMap.adjoint (x:H)=0 := by
  change (Kᗮ.subtypeL).adjoint (x:H)=0
  rw [Submodule.adjoint_subtypeL]
  apply Subtype.ext
  change Kᗮ.starProjection (x:H)=0
  exact Kᗮ.starProjection_apply_eq_zero_iff.mpr (K.le_orthogonal_orthogonal x.property)

theorem seed_history
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H) (hgen : MZRawDyson.GeneratedBy L U) (ρ : ℝ)
    (q : ℝ → K) (r : ℝ → H) (F : ℝ → E)
    (hqc : Continuous q) (hrc : Continuous r) (hFc : Continuous F)
    (hr : ∀ t≥0,r t∈Kᗮ)
    (hg : ∀ t≥0,(MZRaw.prim (fun s => (q s:H)+r s) t,
      (q t:H)-(q 0:H)+(ρ:ℂ) • MZRaw.prim r t-MZRaw.prim (fun s => (F s:H)) t) ∈ L.graph) :
    ∃ r₀ : ℝ → E, Continuous r₀ ∧
      OriginalFeedbackHistory U (J K) ρ (q 0:H) F r₀ (fun s => (q s:H)) := by
  let r₀ := fun s => Kᗮ.orthogonalProjection (r s)
  have hrc₀ := Kᗮ.orthogonalProjection.continuous.comp hrc
  refine ⟨r₀,hrc₀, continuous_subtype_val.comp hqc,rfl,hrc₀.locallyIntegrable,
    hFc.locallyIntegrable,fun t => J_adj_on_K K (q t),?_⟩
  intro t ht
  have hr₀ (s : ℝ) (hs : 0≤s) : J K (r₀ s)=r s :=
    (Kᗮ.starProjection_eq_self_iff).mpr (hr s hs)
  have hin : MZRaw.prim (fun s => (q s:H)+J K (r₀ s)) t =
      MZRaw.prim (fun s => (q s:H)+r s) t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    change (q s:H)+J K (r₀ s)=(q s:H)+r s
    rw [hr₀ s hs.1]
  have hR : J K (MZRaw.prim r₀ t)=MZRaw.prim r t := by
    change (J K).toContinuousLinearMap (∫ s in (0:ℝ)..t, r₀ s)=∫ s in (0:ℝ)..t,r s
    rw [← (J K).toContinuousLinearMap.intervalIntegral_comp_comm (show IntervalIntegrable r₀ volume 0 t from hrc₀.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact hr₀ s hs.1
  have hF : J K (MZRaw.prim F t)=MZRaw.prim (fun s => (F s:H)) t := by
    exact ((J K).toContinuousLinearMap.intervalIntegral_comp_comm (hFc.intervalIntegrable _ _)).symm
  apply (hgen _ _).mp
  have hmap : J K ((ρ:ℂ) • MZRaw.prim r₀ t - MZRaw.prim F t) =
      (ρ:ℂ) • MZRaw.prim r t-MZRaw.prim (fun s => (F s:H)) t := by
    rw [map_sub,map_smul,hR,hF]
  rw [hin,hmap]
  convert hg t ht using 1 <;> abel

end MZFeedbackUnrestricted
