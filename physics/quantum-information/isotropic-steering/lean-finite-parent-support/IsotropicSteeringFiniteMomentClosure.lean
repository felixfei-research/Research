import IsotropicSteeringResponse
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal CompactlySupported BoundedContinuousFunction ContinuousMap
noncomputable section
namespace IsotropicBorel
variable {X Y E : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def FixedMarginal (μ : Measure X) := {ρ : Measure (X × Y) | IsProbabilityMeasure ρ ∧ ρ.map Prod.fst=μ}

theorem weak_fixed_marginal (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : ℕ → Measure (X × Y)) (hρ : ∀ n,ρ n∈FixedMarginal (Y:=Y) μ) :
    ∃ (L : Filter ℕ) (ν : Measure (X × Y)), L.NeBot ∧ L ≤ atTop ∧
      ν ∈ FixedMarginal μ ∧
      ∀ G : C_c(X × Y,ℝ), Tendsto (fun n=>∫ p,G p ∂ρ n) L (𝓝 (∫ p,G p ∂ν)) := by
  obtain ⟨L,ν,hL,hTop,hν,hweak⟩ :=
    compact_joint_probability_weak_filter ρ (fun n=>(hρ n).1)
  letI := hν
  letI := hL
  refine ⟨L,ν,hL,hTop,⟨hν,?_⟩,hweak⟩
  apply compact_measure_ext
  intro g
  let G : C_c(X × Y,ℝ) := ⟨⟨fun p=>g p.1,g.continuous.comp continuous_fst⟩,isClosed_closure.isCompact⟩
  have ht (v : Measure (X × Y)) : (∫ p,G p ∂v)= ∫ x,g x ∂v.map Prod.fst :=
    (integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable).symm
  rw [← ht]
  apply tendsto_nhds_unique (hweak G)
  exact tendsto_const_nhds.congr (fun n=>by rw [ht,(hρ n).2])

def finiteMomentRange {I : Type*} (μ : Measure X) (φ : I → C(X × Y,ℝ)) :
    Set (I → ℝ) :=
  {z | ∃ ρ ∈ FixedMarginal μ, ∀ i,z i=∫ p,φ i p ∂ρ}

theorem finiteMomentRange_closed {I : Type*} [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : I → C(X × Y,ℝ)) :
    IsClosed (finiteMomentRange μ φ) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hz
  choose ρ hρ hM using hs
  obtain ⟨L,ν,hL,hTop,hν,hweak⟩ := weak_fixed_marginal μ ρ hρ
  letI := hL
  refine ⟨ν,hν,fun i=>?_⟩
  let G : C_c(X × Y,ℝ) := ⟨φ i,isClosed_closure.isCompact⟩
  exact tendsto_nhds_unique (((tendsto_pi_nhds.mp ht i).mono_left hTop).congr (fun n=>hM n i))
    (hweak G)

theorem finiteMomentRange_compact {I : Type*} [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : I → C(X × Y,ℝ)) :
    IsCompact (finiteMomentRange μ φ) := by
  have ib (i : I) : ∃ b : ℝ, 0 ≤ b ∧ ∀ p, ‖φ i p‖ ≤ b := by
    obtain ⟨b,hb⟩ := (isCompact_univ.image (φ i).continuous.norm).bddAbove
    exact ⟨max 0 b,le_max_left _ _,fun p=>(hb ⟨p,mem_univ _,rfl⟩).trans (le_max_right _ _)⟩
  choose b hb hφ using ib
  refine (isCompact_pi_infinite fun i=>isCompact_Icc (a:= -b i) (b:=b i)).of_isClosed_subset
    (finiteMomentRange_closed μ φ) ?_
  rintro z ⟨ρ,hρ,hz⟩ i
  letI := hρ.1
  have hi : Integrable (φ i) ρ :=
    (φ i).continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hnorm : ‖∫ p,φ i p ∂ρ‖ ≤ ∫ _ : X × Y,b i ∂ρ :=
    (norm_integral_le_integral_norm (φ i)).trans
      (integral_mono hi.norm (integrable_const (b i)) (hφ i))
  rw [integral_const,measureReal_univ_eq_one,one_smul,← hz i] at hnorm
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using hnorm)

theorem mix_fixedMarginal {μ : Measure X} {ρ σ : Measure (X × Y)}
    (hρ : ρ ∈ FixedMarginal μ) (hσ : σ ∈ FixedMarginal μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (ENNReal.ofReal a • ρ + ENNReal.ofReal b • σ) ∈ FixedMarginal μ := by
  letI := hρ.1
  letI := hσ.1
  have htotal : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb,hab, ENNReal.ofReal_one]
  refine ⟨⟨?_⟩,?_⟩
  · simpa [Measure.add_apply,Measure.smul_apply,htotal,measure_univ] using htotal
  · rw [Measure.map_add _ _ measurable_fst,Measure.map_smul,Measure.map_smul,hρ.2,hσ.2,
      ← add_smul,htotal,one_smul]

theorem finiteMomentRange_convex {I : Type*}
    (μ : Measure X) (φ : I → C(X × Y,ℝ)) : Convex ℝ (finiteMomentRange μ φ) := by
  rintro z ⟨ρ,hρ,hz⟩ y ⟨σ,hσ,hy⟩ a b ha hb hab
  refine ⟨ENNReal.ofReal a • ρ + ENNReal.ofReal b • σ,mix_fixedMarginal hρ hσ ha hb hab,fun i=>?_⟩
  let G : C_c(X × Y,ℝ) := ⟨φ i,isClosed_closure.isCompact⟩
  haveI := hρ.1
  haveI := hσ.1
  have hρi : Integrable (φ i) ρ := G.continuous.integrable_of_hasCompactSupport G.hasCompactSupport
  have hσi : Integrable (φ i) σ := G.continuous.integrable_of_hasCompactSupport G.hasCompactSupport
  rw [integral_add_measure (hρi.smul_measure ENNReal.ofReal_lt_top.ne)
    (hσi.smul_measure ENNReal.ofReal_lt_top.ne),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  simp [hz,hy]

#print axioms finiteMomentRange_closed
#print axioms finiteMomentRange_convex
end IsotropicBorel
