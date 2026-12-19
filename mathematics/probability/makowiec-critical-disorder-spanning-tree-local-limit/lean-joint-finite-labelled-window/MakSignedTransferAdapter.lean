import MakCutSlotAlignment
open MeasureTheory Filter Set Finset
open scoped Topology
namespace MakWindow
variable {Ω E I : Type*} [MeasurableSpace Ω] [DecidableEq I] [DecidableEq E]
    [Fintype I] [Countable E]

def signedOptionalKernel (s : Ω→Option (I↪E)) (sgn : Ω→I→ℝ)
    (K : Ω→E→E→ℝ) : Ω→I→I→ℝ :=
  fun ω i j => sgn ω i*optionalKernel s K ω i j*sgn ω j

theorem signed_optional_minor (s : Ω→Option (I↪E)) (sgn : Ω→I→ℝ)
    (K : Ω→E→E→ℝ) (hs : ∀ ω i,(sgn ω i)^2=1) (ω : Ω) (A : Finset I) :
    minor A (signedOptionalKernel s sgn K ω)=minor A (optionalKernel s K ω) :=
  determinant_sign_conjugation (fun i j : {i // i∈A} => optionalKernel s K ω i.val j.val)
    (fun i => sgn ω i.val) (fun i => by simpa [pow_two] using hs ω i.val)

theorem optional_kernel_meas (s : Ω→Option (I↪E)) (K : Ω→E→E→ℝ)
    (hs : ∀ f,MeasurableSet {ω | s ω=f})
    (hK : ∀ e f,Measurable (fun ω => K ω e f)) :
    Measurable (optionalKernel s K) := by
  letI : Countable (I↪E) := Function.Injective.countable
    (show Function.Injective (fun f : I↪E => (f : I→E)) from Function.Embedding.coe_injective)
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  let W : Ω→Option (I↪E)→ℝ := fun ω p => match p with
    | none => 0
    | some f => K ω (f i) (f j)
  have hh : (fun ω => optionalKernel s K ω i j) = (fun ω => W ω (s ω)) := by
    funext ω
    cases h : s ω <;> simp [optionalKernel,W,h]
  rw [hh]
  apply measurable_chosen_row W s _ hs
  rintro (_|u)
  · exact measurable_const
  · exact hK (u i) (u j)

theorem optional_minor_bound (s : Ω→Option (I↪E)) (K : Ω→E→E→ℝ)
    (hB : ∀ ω A,|minor A (K ω)|≤1) (ω : Ω) (A : Finset I) :
    |minor A (optionalKernel s K ω)|≤1 := by
  cases hs : s ω with
  | none =>
    have he : optionalKernel s K ω=(fun _ _ => 0) := by funext i j; exact by simp [optionalKernel,hs]
    rw [he,←missing_fiber_conditional A ω]
    unfold oneIf
    split_ifs <;> norm_num
  | some f =>
    have he : optionalKernel s K ω=(fun i j => K ω (f i) (f j)) := by
      funext i j; simp [optionalKernel,hs]
    rw [he,minor_reindex]
    exact hB _ _

theorem optional_projection_entry_meas (s : Ω→Option (I↪E)) (mark : Ω→E→Bool)
    (hs : ∀ f,MeasurableSet {ω | s ω=f})
    (hmark : ∀ e,Measurable (fun ω => mark ω e)) (i : I) :
    Measurable (fun ω => optionalMark s mark ω i) := by
  letI : Countable (I↪E) := Function.Injective.countable
    (show Function.Injective (fun f : I↪E => (f : I→E)) from Function.Embedding.coe_injective)
  intro U hU
  let W (b : Option (I↪E)) := fun ω => match b with
    | none => false
    | some f => mark ω (f i)
  have hw (b) : Measurable (W b) := by cases b; exact measurable_const; exact hmark _
  have he : ((fun ω => optionalMark s mark ω i) ⁻¹' U) =
      ⋃ b : Option (I↪E),{ω | s ω=b} ∩ (W b) ⁻¹' U := by
    ext ω
    simp only [Set.mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    have hh : optionalMark s mark ω i=W (s ω) ω := by
      cases h : s ω <;> simp [optionalMark,W,h]
    rw [hh]
    exact ⟨fun h => ⟨s ω,rfl,h⟩,fun ⟨b,h,h'⟩ => h.symm ▸ h'⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => (hs b).inter (hw b hU)

end MakWindow

namespace MakWindow
open MeasureTheory
variable {Ω E I : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq I] [DecidableEq E]
    [Fintype I] [Countable E]

theorem HasConditionalTransfer.signed_optional
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (mark : Ω→E→Bool) (K : Ω→E→E→ℝ) (env : MeasurableSpace Ω) (he : env≤mΩ)
    (h : @HasConditionalTransfer E _ Ω mΩ μ mark K env)
    (hmark : ∀ e,@Measurable Ω Bool mΩ inferInstance (fun ω => mark ω e))
    (hK : ∀ e f,@Measurable Ω ℝ mΩ inferInstance (fun ω => K ω e f))
    (hKb : ∀ ω A,|minor A (K ω)|≤1)
    (s : Ω→Option (I↪E)) (sgn : Ω→I→ℝ) (hs : ∀ ω i,(sgn ω i)^2=1)
    (hSm : ∀ f,@MeasurableSet Ω env {ω | s ω=f}) :
    @HasConditionalTransfer I _ Ω mΩ μ (optionalMark s mark) (signedOptionalKernel s sgn K) env := by
  letI : MeasurableSpace Ω := mΩ
  have hS (u) : MeasurableSet {ω | s ω=u} := he _ (hSm u)
  have hm (i) := optional_projection_entry_meas s mark hS hmark i
  have hK' := optional_kernel_meas s K hS hK
  have hi (A : Finset I) : Integrable (fun ω => minor A (optionalKernel s K ω)) μ := by
    apply (integrable_const (1:ℝ)).mono' ((minor_continuous A).measurable.comp hK').aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact optional_minor_bound s K hKb ω A
  have hB (A : Finset I) : ∀ᵐ ω ∂μ,|minor A (optionalKernel s K ω)|≤1 :=
    Filter.Eventually.of_forall fun ω => optional_minor_bound s K hKb ω A
  have hh := h.random_optional_reindex mark K env he s hSm hm hi hB
  intro A F hm hf
  simp_rw [fun ω => signed_optional_minor s sgn K hs ω A]
  exact hh A F hm hf

end MakWindow
