import IsotropicSteeringCompactModels
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory ContinuousMap
noncomputable section
namespace IsotropicBorel

def CompactLabel := Icc (-(Real.pi / 2)) (Real.pi / 2)
instance : MetricSpace CompactLabel := inferInstanceAs (MetricSpace (Icc _ _))
instance : MeasurableSpace CompactLabel := inferInstanceAs (MeasurableSpace (Icc _ _))
instance : BorelSpace CompactLabel := inferInstanceAs (BorelSpace (Icc _ _))
instance : CompactSpace CompactLabel := isCompact_iff_compactSpace.mp isCompact_Icc

theorem compact_label_embedding {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] :
    ∃ e : Ω → CompactLabel, MeasurableEmbedding e := by
  obtain ⟨e,he⟩ := exists_measurableEmbedding_real (α:=Ω)
  let f : ℝ → CompactLabel :=
    fun t => ⟨Real.arctan t,Ioo_subset_Icc_self (Real.arctan_mem_Ioo t)⟩
  have hf : Continuous f := Real.continuous_arctan.subtype_mk _
  have hfi : Function.Injective f := fun x y h => Real.arctan_injective (congrArg (fun p : CompactLabel => (p : ℝ)) h)
  exact ⟨f ∘ e,(hf.measurableEmbedding hfi).comp he⟩

theorem labelMoment_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure (X × Y)) : labelMoment (fun _=>1) ν = ν.map Prod.snd := by
  simp [labelMoment]

theorem standard_borel_outcome_model {X Ω I : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : I → C(X,ℝ≥0))
    (τ : I → Measure Ω) [∀ i, IsFiniteMeasure (τ i)]
    (i₀ : I) (htrace : ∀ x,w i₀ x=1)
    (hfin : ∀ (N : ℕ) (q : Ω → Fin N), Measurable q →
      ∃ κ : Kernel X (Fin N), IsMarkovKernel κ ∧
        ∀ i, labelMoment (fun x=>(w i x : ℝ≥0∞)) (μ ⊗ₘ κ) = (τ i).map q) :
    ∃ (e : Ω → CompactLabel) (_he : MeasurableEmbedding e)
      (ν : Measure (X × CompactLabel)), IsProbabilityMeasure ν ∧
        ν.map Prod.fst = μ ∧ ν (Prod.snd ⁻¹' (range e)ᶜ) = 0 ∧
        (∀ i,labelMoment (fun x=>(w i x : ℝ≥0∞)) ν = (τ i).map e) ∧
        ∃ κ : Kernel X Ω, IsMarkovKernel κ ∧
          ∀ i,labelMoment (fun x=>(w i x : ℝ≥0∞)) (μ ⊗ₘ κ) = τ i := by
  obtain ⟨e,he⟩ := compact_label_embedding (Ω:=Ω)
  have hf (N : ℕ) (q : CompactLabel → Fin N) (hq : Measurable q) :
      ∃ ν : Measure (X × Fin N), IsProbabilityMeasure ν ∧ ν.map Prod.fst = μ ∧
        ∀ i,labelMoment (fun x=>(w i x : ℝ≥0∞)) ν = ((τ i).map e).map q := by
    obtain ⟨κ,hκ,hm⟩ := hfin N (q ∘ e) (hq.comp he.measurable)
    letI := hκ
    refine ⟨μ ⊗ₘ κ,inferInstance,?_,fun i=>?_⟩
    · exact Measure.fst_compProd μ κ
    · rw [hm,Measure.map_map hq he.measurable]
  obtain ⟨ν,hν,hνfst,hνmom⟩ := compact_outcome_joint μ w (fun i=>(τ i).map e) hf
  have ht : ν.map Prod.snd = (τ i₀).map e := by
    have h := hνmom i₀
    simpa [htrace,labelMoment_one] using h
  have hzero : ν (Prod.snd ⁻¹' (range e)ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd he.measurableSet_range.compl,ht,
      Measure.map_apply he.measurable he.measurableSet_range.compl]
    have hn : e ⁻¹' (range e)ᶜ = ∅ := by ext y; simp
    rw [hn,measure_empty]
  obtain ⟨r,hr,hre⟩ := he.exists_measurable_extend (g:=id) measurable_id (fun _=>inferInstance)
  let a : X × CompactLabel → X × Ω := fun p=>(p.1,r p.2)
  have ha : Measurable a := measurable_fst.prodMk (hr.comp measurable_snd)
  let γ := ν.map a
  letI := hν
  have hγfst : γ.map Prod.fst = μ := by
    change (ν.map a).map Prod.fst = μ
    rw [Measure.map_map measurable_fst ha]
    exact hνfst
  have hγmom (i : I) : labelMoment (fun x=>(w i x : ℝ≥0∞)) γ = τ i := by
    have hw : Measurable (fun x => (w i x : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp (w i).continuous.measurable
    change labelMoment (fun x=>(w i x : ℝ≥0∞)) (ν.map a) = τ i
    rw [labelMoment_map _ hw _ hr,hνmom,Measure.map_map hr he.measurable,hre,Measure.map_id]
  let κ := condDistrib Prod.snd Prod.fst γ
  have hdis : μ ⊗ₘ κ = γ := by
    rw [← hγfst]
    change (γ.map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst γ = _
    rw [compProd_map_condDistrib measurable_snd.aemeasurable]
    have heq : (fun p : X × Ω => (p.1,p.2)) = id := by funext p; rfl
    rw [heq,Measure.map_id]
  exact ⟨e,he,ν,hν,hνfst,hzero,hνmom,κ,inferInstance,by rw [hdis]; exact hγmom⟩

#print axioms compact_label_embedding
#print axioms standard_borel_outcome_model
end IsotropicBorel
