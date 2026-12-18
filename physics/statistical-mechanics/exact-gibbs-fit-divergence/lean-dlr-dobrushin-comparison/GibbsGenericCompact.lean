import GibbsMultisite
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open scoped ENNReal
open Set Filter MeasureTheory
namespace GibbsFit.Binary
variable {Ω : Type*} [TopologicalSpace Ω] [Nonempty Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
local notation "Cc" => CompactlySupportedContinuousMap Ω ℝ
theorem generalHas_ultralimit_compact_integral (F : Ultrafilter ℕ)
    (μ : ℕ → Measure Ω) (hμ : ∀ n,IsProbabilityMeasure (μ n)) (f : Cc) :
    Tendsto (fun n => ∫ x, f x ∂μ n) (F : Filter ℕ)
      (nhds (limUnder (F : Filter ℕ) (fun n => ∫ x,f x ∂μ n))) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=Ω))
    f.continuous.norm.continuousOn
  let K := ‖f x‖
  have hf (n : ℕ) : (∫ y, f y ∂μ n) ∈ Icc (-K) K := by
    letI := hμ n
    have hc : ‖∫ y,f y ∂μ n‖ ≤ K := by
      have h := norm_integral_le_of_norm_le_const (μ:=μ n) (f:=⇑f) (C:=K)
        (Eventually.of_forall (fun y => hx (mem_univ y)))
      simpa using h
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hc)
  have hM : ↑(F.map (fun n => ∫ x, f x ∂μ n)) ≤ 𝓟 (Icc (-K) K) :=
    (show Tendsto (fun n => ∫ x,f x ∂μ n) (F:Filter ℕ) (𝓟 (Icc (-K) K)) from
      tendsto_principal.mpr (Eventually.of_forall hf))
  obtain ⟨y,_,hy⟩ := (isCompact_Icc (a:=-K) (b:=K)).ultrafilter_le_nhds _ hM
  have ht : Tendsto (fun n => ∫ x,f x ∂μ n) (F:Filter ℕ) (nhds y) := hy
  rwa [ht.limUnder_eq]

noncomputable def generalCompactIntegralFunctional (F : Ultrafilter ℕ)
    (μ : ℕ → Measure Ω) (hμ : ∀ n,IsProbabilityMeasure (μ n)) : Cc →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f => limUnder (F:Filter ℕ) (fun n => ∫ x, f x ∂μ n)
      map_add' := by
        intro f g
        have hf := generalHas_ultralimit_compact_integral F μ hμ f
        have hg := generalHas_ultralimit_compact_integral F μ hμ g
        have hh := generalHas_ultralimit_compact_integral F μ hμ (f+g)
        refine tendsto_nhds_unique hh ((hf.add hg).congr ?_)
        intro n
        letI := hμ n
        have hF := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport (μ:=μ n)
        have hG := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport (μ:=μ n)
        exact (integral_add hF hG).symm
      map_smul' := by
        intro c f
        have hf := generalHas_ultralimit_compact_integral F μ hμ f
        have hh := generalHas_ultralimit_compact_integral F μ hμ (c • f)
        refine tendsto_nhds_unique hh ((tendsto_const_nhds.mul hf).congr ?_)
        intro n
        exact (integral_const_mul c _).symm }
  monotone' := by
    intro f g h
    exact le_of_tendsto_of_tendsto (generalHas_ultralimit_compact_integral F μ hμ f)
      (generalHas_ultralimit_compact_integral F μ hμ g) (Eventually.of_forall (fun n => by
        letI := hμ n
        exact integral_mono
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
          (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) h))

noncomputable def compactSpaceOne : Cc :=
  ⟨⟨1,continuous_const⟩, HasCompactSupport.of_compactSpace _⟩

theorem general_exists_actual_weak_ultralimit (F : Ultrafilter ℕ)
    (μ : ℕ → Measure Ω) (hμ : ∀ n,IsProbabilityMeasure (μ n)) :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ∀ f : Cc,
      Tendsto (fun n => ∫ x,f x ∂μ n) (F:Filter ℕ) (nhds (∫ x,f x ∂ν)) := by
  let L := generalCompactIntegralFunctional F μ hμ
  let ν := RealRMK.rieszMeasure L
  have he (f : Cc) : ∫ x,f x ∂ν = L f := RealRMK.integral_rieszMeasure L f
  have ht (f : Cc) : Tendsto (fun n => ∫ x,f x ∂μ n) (F:Filter ℕ) (nhds (∫ x,f x ∂ν)) := by
    rw [he]
    exact generalHas_ultralimit_compact_integral F μ hμ f
  refine ⟨ν,⟨?_⟩,ht⟩
  have ent : (fun n => ∫ x, compactSpaceOne x ∂μ n) = (fun _ => (1:ℝ)) := by
    funext n
    letI := hμ n
    change (∫ _x, (1:ℝ) ∂μ n)=1
    simp
  have hh := ht compactSpaceOne
  rw [ent] at hh
  have hy := tendsto_nhds_unique hh tendsto_const_nhds
  change (∫ _x, (1:ℝ) ∂ν)=1 at hy
  have hz : ν.real univ = 1 := by simpa using hy
  exact (ENNReal.toReal_eq_one_iff _).mp hz
#print axioms general_exists_actual_weak_ultralimit
end GibbsFit.Binary

