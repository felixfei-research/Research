import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Ultrafilter

open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported
noncomputable section
namespace IsotropicBorel
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

def unitContinuousTest : C_c(X,ℝ) :=
  ⟨ContinuousMap.const X 1,isClosed_closure.isCompact⟩

set_option maxHeartbeats 1300000 in
theorem compact_joint_probability_weak_filter (ρ : ℕ→Measure X)
    (hρ : ∀ n,IsProbabilityMeasure (ρ n)) :
    ∃ (L : Filter ℕ) (ν : Measure X), L.NeBot ∧ L≤atTop ∧ IsProbabilityMeasure ν ∧
      ∀ f : C_c(X,ℝ), Tendsto (fun n=>∫ x,f x ∂ρ n) L (𝓝 (∫ x,f x ∂ν)) := by
  classical
  have ib (f : C_c(X,ℝ)) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, ‖f x‖≤a := by
    obtain ⟨a,ha⟩ := (isCompact_univ.image (f.continuous.norm)).bddAbove
    exact ⟨max 0 a,le_max_left _ _,fun x=>(ha ⟨x,mem_univ x,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hFB using ib
  let k : (C_c(X,ℝ) → ℝ) → Prop := fun u => ∀ f,u f∈Icc (-B f) (B f)
  have hk : IsCompact {u | k u} := isCompact_pi_infinite fun _=>isCompact_Icc
  let U := fun (n : ℕ) (f : C_c(X,ℝ))=>∫ x,f x ∂ρ n
  have hU (n : ℕ) : k (U n) := by
    haveI := hρ n
    intro f
    have hf := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport (μ:=ρ n)
    have hM := (norm_integral_le_integral_norm f).trans
      (integral_mono hf.norm (integrable_const (B f)) (hFB f))
    rw [integral_const,measureReal_univ_eq_one,one_smul] at hM
    exact abs_le.mp (by simpa [U,Real.norm_eq_abs] using hM)
  obtain ⟨u,hu,hcl⟩ := hk.exists_clusterPt
    (f:=Filter.map U atTop) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hU)))
  obtain ⟨L,hLt,ht⟩ := mapClusterPt_iff_ultrafilter.mp (show MapClusterPt u atTop U from hcl)
  have hT (f : C_c(X,ℝ)) : Tendsto (fun n=>U n f) (L : Filter ℕ) (𝓝 (u f)) :=
    tendsto_pi_nhds.mp ht f
  let A : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := u
      map_add' := by
        intro f g
        have he (n : ℕ) : U n (f+g)=U n f+U n g := by
          haveI := hρ n
          exact integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
            (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
        exact tendsto_nhds_unique ((hT (f+g)).congr he) ((hT f).add (hT g))
      map_smul' := by
        intro a f
        have he (n : ℕ) : U n (a • f)=a*U n f := integral_const_mul _ _
        exact tendsto_nhds_unique ((hT (a • f)).congr he) ((hT f).const_mul a)
      monotone' := by
        intro f g hfg
        refine le_of_tendsto_of_tendsto (hT f) (hT g) (Eventually.of_forall fun n=>?_ )
        haveI := hρ n
        exact integral_mono (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
          (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) (fun x=>hfg x) }
  let ν := RealRMK.rieszMeasure A
  have hI (f : C_c(X,ℝ)) : (∫ x,f x ∂ν)=u f := RealRMK.integral_rieszMeasure A f
  have hEin : u (unitContinuousTest (X:=X))=1 := by
    have hT1 := hT (unitContinuousTest (X:=X))
    have he (n : ℕ) : U n (unitContinuousTest (X:=X)) = 1 := by
      haveI := hρ n
      change (∫ _ : X, (1:ℝ) ∂ρ n)=1
      simp [integral_const,measureReal_univ_eq_one]
    exact tendsto_nhds_unique (hT1.congr he) tendsto_const_nhds
  have hN : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h := (hI (unitContinuousTest (X:=X))).trans hEin
    change (∫ _ : X, (1:ℝ) ∂ν)=1 at h
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,ENNReal.toReal_eq_one_iff] using h
  exact ⟨L,ν,inferInstance,hLt,hN,fun f=>by rw [hI]; exact hT f⟩

#print axioms compact_joint_probability_weak_filter
end IsotropicBorel
