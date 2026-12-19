import MakFiniteTrace
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open MeasureTheory Finset Matrix
namespace MakWindow
variable {Ω V : Type*} [Fintype V] [DecidableEq V]
variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def treeMark (T : Ω → SimpleGraph V) (ω : Ω) (e : Sym2 V) : Bool := by
  classical
  exact decide (e∈(T ω).edgeSet)

theorem singleton_minor {E : Type*} [DecidableEq E] (e : E) (K : E → E → ℝ) :
    minor {e} K = K e e := by
  unfold minor
  let i : {x // x ∈ ({e}:Finset E)} := ⟨e,mem_singleton_self e⟩
  letI : Subsingleton {x // x ∈ ({e}:Finset E)} := by
    constructor
    intro a b
    apply Subtype.ext
    exact (mem_singleton.mp a.property).trans (mem_singleton.mp b.property).symm
  exact Matrix.det_eq_elem_of_subsingleton _ i

/-- The expected trace identity for actual spanning-tree marks. Its only
law-specific prior is the conditional singleton transfer current formula. -/
theorem expected_true_tree_trace (T : Ω → SimpleGraph V)
    (ht : ∀ᵐ ω ∂μ, (T ω).IsTree)
    (hMark : ∀ e, @Measurable Ω Bool m inferInstance (fun ω => treeMark T ω e))
    (K : Ω → Sym2 V → Sym2 V → ℝ) (env : MeasurableSpace Ω)
    (hT : @HasConditionalTransfer (Sym2 V) _ Ω m μ (treeMark T) K env)
    (hKi : ∀ e, Integrable (fun ω => K ω e e) μ) :
    (∫ ω, ∑ e : Sym2 V, K ω e e ∂μ) = (Fintype.card V : ℝ)-1 := by
  classical
  let i : Ω → Sym2 V → ℝ := fun ω e => oneIf (includes (treeMark T) {e} ω)
  have hi (e) : Integrable (fun ω => i ω e) μ := by
    have h : (fun ω => i ω e) =
      ({ω | treeMark T ω e = true} : Set Ω).indicator (fun _ => (1:ℝ)) := by
      funext ω
      simp [i,includes,oneIf,Set.indicator]
    rw [h]
    exact (integrable_const _).indicator ((hMark e) (measurableSet_singleton true))
  have hp (e) : (∫ ω, i ω e ∂μ) = ∫ ω, K ω e e ∂μ := by
    simpa [i, singleton_minor] using hT {e} (fun _ => 1) measurable_const ⟨1,by simp⟩
  have hsum : (fun ω => ∑ e : Sym2 V, i ω e) =ᵐ[μ] (fun _ => (Fintype.card V : ℝ)-1) := by
    filter_upwards [ht] with ω hTree
    let G := T ω
    letI : Fintype G.edgeSet := Fintype.ofFinite _
    have hCard := hTree.card_edgeFinset
    have he : ∀ e, i ω e = if e∈G.edgeFinset then (1:ℝ) else 0 := by
      intro e
      simp [i,includes,oneIf,treeMark,G]
    change ∑ e : Sym2 V, i ω e = _
    simp_rw [he]
    rw [← sum_filter]
    have hh : (univ.filter (fun e => e∈G.edgeFinset)) = G.edgeFinset := by ext e; simp only [mem_filter,mem_univ,true_and]
    rw [hh]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast hCard))
  calc
    _ = ∑ e : Sym2 V, (∫ ω, K ω e e ∂μ) := integral_finset_sum _ (fun e _ => hKi e)
    _ = ∑ e : Sym2 V, (∫ ω, i ω e ∂μ) := sum_congr rfl (fun e _ => (hp e).symm)
    _ = ∫ ω, ∑ e : Sym2 V, i ω e ∂μ := (integral_finset_sum _ (fun e _ => hi e)).symm
    _ = _ := by rw [integral_congr_ae hsum]; simp

end MakWindow
