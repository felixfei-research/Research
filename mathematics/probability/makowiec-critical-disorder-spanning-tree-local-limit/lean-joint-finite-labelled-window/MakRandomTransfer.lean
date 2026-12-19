import MakTransferReindex
open Set Filter Finset MeasureTheory
namespace MakWindow
variable {I E Ω : Type*} [DecidableEq I] [DecidableEq E] [Fintype I] [Countable E]

def optionalMark (s : Ω→Option (I↪E)) (mark : Ω→E→Bool) (ω : Ω) (i : I) : Bool :=
  match s ω with
  | some f => mark ω (f i)
  | none => false

def optionalKernel (s : Ω→Option (I↪E)) (K : Ω→E→E→ℝ) (ω : Ω) (i j : I) : ℝ :=
  match s ω with
  | some f => K ω (f i) (f j)
  | none => 0

theorem missing_fiber_conditional {Ω I : Type*} [DecidableEq I] (A : Finset I) (ω : Ω) :
    oneIf (includes (fun (_ : Ω) (_ : I) => false) A ω) = minor A (fun _ _ => 0) := by
  classical
  by_cases h : A.Nonempty
  · obtain ⟨i,hi⟩ := h
    have he : ¬includes (fun (_ : Ω) (_ : I) => false) A ω := fun hh => by simpa using hh i hi
    letI : Nonempty {i // i∈A} := ⟨⟨i,hi⟩⟩
    have hm : (fun _ _ : {i // i∈A} => (0:ℝ)) = (0:Matrix _ _ ℝ) := rfl
    rw [minor,hm,Matrix.det_zero]
    · simp [oneIf,he]
    · exact inferInstance
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [oneIf,includes,minor,Matrix.det_isEmpty]

theorem HasConditionalTransfer.random_optional_reindex {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ]
    (mark : Ω→E→Bool) (K : Ω→E→E→ℝ) (env : MeasurableSpace Ω) (he : env≤mΩ)
    (h : @HasConditionalTransfer E _ Ω mΩ μ mark K env)
    (s : Ω→Option (I↪E))
    (hs : ∀ f,@MeasurableSet Ω env {ω | s ω=f})
    (hM : ∀ i,@Measurable Ω Bool mΩ inferInstance (fun ω => optionalMark s mark ω i))
    (hK : ∀ A : Finset I,Integrable (fun ω => minor A (optionalKernel s K ω)) μ)
    (hB : ∀ A : Finset I,∀ᵐ ω ∂μ,|minor A (optionalKernel s K ω)|≤1) :
    @HasConditionalTransfer I _ Ω mΩ μ (optionalMark s mark) (optionalKernel s K) env := by
  classical
  letI : Countable (I↪E) := Function.Injective.countable
    (show Function.Injective (fun f : I↪E => (f : I→E)) from Function.Embedding.coe_injective)
  letI : MeasurableSpace Ω := mΩ
  intro A F hF hFB
  obtain ⟨C,hC⟩ := hFB
  let Z (ω : Ω) := F ω*oneIf (includes (optionalMark s mark) A ω)
  let W (ω : Ω) := F ω*minor A (optionalKernel s K ω)
  let U (f : Option (I↪E)) := {ω | s ω=f}
  have hm : ∀ f,MeasurableSet (U f) := fun f => he _ (hs f)
  have hf := (hF.mono he le_rfl).aestronglyMeasurable (μ := μ)
  have hZI : Integrable Z μ := by
    have heq : Z = ({ω | includes (optionalMark s mark) A ω} : Set Ω).indicator F := by
      funext ω
      by_cases h : includes (optionalMark s mark) A ω <;> simp [Z,oneIf,Set.indicator,h]
    rw [heq]
    exact ((integrable_const C).mono' hf (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)).indicator (measurable_includes (optionalMark s mark) hM A)
  have hWI : Integrable W μ := by
    apply (integrable_const C).mono' (hf.mul (hK A).aestronglyMeasurable)
    filter_upwards [hB A] with ω hω
    change |F ω*minor A (optionalKernel s K ω)| ≤ C
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans (by simpa using hC ω)
  have hUn : (⋃ f,U f)=Set.univ := by ext ω; simp [U]
  have hDis : Pairwise (fun f g => Disjoint (U f) (U g)) := by
    intro f g hfg
    apply Set.disjoint_left.mpr
    intro ω hf hg
    exact hfg (hf.symm.trans hg)
  have hEach (f) : (∫ ω in U f,Z ω ∂μ)=∫ ω in U f,W ω ∂μ := by
    cases f with
    | none =>
      apply setIntegral_congr_fun (hm _)
      intro ω hw
      have hs' : s ω=none := hw
      have hk : optionalKernel s K ω = (fun _ _ => (0:ℝ)) := by
        funext i j
        simp [optionalKernel,hs']
      have hm : includes (optionalMark s mark) A ω ↔ includes (fun (_ : Ω) (_ : I) => false) A ω := by
        simp [includes,optionalMark,hs']
      dsimp only [Z,W]
      rw [hk,propext hm,missing_fiber_conditional]
    | some f =>
      let G := (U (some f)).indicator F
      have hG : @Measurable Ω ℝ env inferInstance G := hF.indicator (hs (some f))
      have hGB (ω) : |G ω|≤C := by
        by_cases hg : ω∈U (some f)
        · simpa [G,Set.indicator,hg] using hC ω
        · simp [G,Set.indicator,hg]; exact (abs_nonneg (F ω)).trans (hC ω)
      have hh := (HasConditionalTransfer.fixed_reindex mark K env h f) A G hG ⟨C,hGB⟩
      rw [←integral_indicator (hm _),←integral_indicator (hm _)]
      convert hh using 2 <;> (funext ω; by_cases hh : s ω=some f <;>
        simp [Z,W,G,U,Set.indicator,includes,optionalMark,optionalKernel,hh,minor])
  change (∫ ω,Z ω ∂μ)=∫ ω,W ω ∂μ
  calc
    _ = ∫ ω in ⋃ f,U f,Z ω ∂μ := by rw [hUn,setIntegral_univ]
    _ = ∑' f,∫ ω in U f,Z ω ∂μ := integral_iUnion hm hDis hZI.integrableOn
    _ = ∑' f,∫ ω in U f,W ω ∂μ := by simp_rw [hEach]
    _ = ∫ ω in ⋃ f,U f,W ω ∂μ := (integral_iUnion hm hDis hWI.integrableOn).symm
    _ = _ := by rw [hUn,setIntegral_univ]
end MakWindow
