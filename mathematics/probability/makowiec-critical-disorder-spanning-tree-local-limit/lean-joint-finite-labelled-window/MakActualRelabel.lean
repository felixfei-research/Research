import MakPhysicalPatch

open MeasureTheory Filter Set
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev vertexAt (n : ℕ) := Fin (n+1)
abbrev finiteRelabel (n : ℕ) := vertexAt n ↪ PWVertex

noncomputable instance finiteRelabel_encodable (n : ℕ) : Encodable (finiteRelabel n) := by
  letI : Countable (finiteRelabel n) := Function.Injective.countable
    (show Function.Injective (fun f : finiteRelabel n => (f : vertexAt n → PWVertex)) from
      Function.Embedding.coe_injective)
  exact Encodable.ofCountable _

noncomputable instance finiteRelabel_measurableSpace (n : ℕ) : MeasurableSpace (finiteRelabel n) := ⊤

def defaultFiniteRelabel (n : ℕ) : finiteRelabel n :=
  ⟨fun i => [i.val], by intro x y h; exact Fin.ext (by simpa using h)⟩

noncomputable def actualFinitePatch (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ)
    (root : ∀ n, Ω→vertexAt n) (S : ℕ→ℝ) (r : ℕ→ℕ) (n m : ℕ) (ω : Ω) :
    CostPatch (vertexAt n) :=
  completeCostPatch (c n ω) (S m) (r m) (root n ω)

noncomputable def actualLimitPatch (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (m : ℕ) (ω : Ω) : CostPatch PWVertex :=
  pwitCostPatch (gaps ω) (arr ω) (S m) (r m) []

def originalUnmarkedPatch (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ)
    (root : ∀ n, Ω→vertexAt n) (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (n : ℕ) (ω : Ω) (m : ℕ) (p : finiteRelabel n) : Prop :=
  matchedPrefix (fun k => actualFinitePatch c root S r n k ω)
    (fun k => actualLimitPatch gaps arr S r k ω) p (root n ω) [] m

theorem actual_finite_patch_measurable (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ)
    (root : ∀ n, Ω→vertexAt n) (S : ℕ→ℝ) (r : ℕ→ℕ) (n m : ℕ)
    (hroot : ∀ v : vertexAt n, MeasurableSet {ω | root n ω = v})
    (hc : ∀ e,Measurable (fun ω => c n ω e)) :
    MeasurableCostPatch (actualFinitePatch c root S r n m) := by
  let P := fun v : vertexAt n => fun ω => completeCostPatch (c n ω) (S m) (r m) v
  have hP (v) : MeasurableCostPatch (P v) :=
    measurable_completeCostPatch (c n) (S m) (r m) v hc
  refine ⟨?_,(hP 0).adjacent,(hP 0).cost⟩
  intro x
  have he : {ω | x∈(actualFinitePatch c root S r n m ω).vertices} =
      ⋃ v : vertexAt n, {ω | root n ω=v} ∩ {ω | x∈(P v ω).vertices} := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
    refine ⟨fun h => ⟨root n ω,rfl,h⟩,?_⟩
    rintro ⟨v,h,h'⟩
    simpa [actualFinitePatch,h,P] using h'
  rw [he]
  exact MeasurableSet.iUnion fun v => (hroot v).inter ((hP v).vertices x)

/-- Actual finite/PWIT chart selection. Its supplied existence premise is the
classical *unmarked* local weak coupling restricted to original graph-cost
patches, not mark agreement, resolvent convergence or an integration bound. -/
theorem actual_unmarked_relabel (μ : Measure Ω)
    (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ)
    (hc : ∀ n e, Measurable (fun ω => c n ω e))
    (hroot : ∀ n (v : vertexAt n), MeasurableSet {ω | root n ω=v})
    (hg : ∀ u j,Measurable (fun ω => gaps ω u j))
    (hPrior : ∀ m, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∃ p : finiteRelabel n, originalUnmarkedPatch c root gaps arr S r n ω m p) :
    ∃ e : ∀ n, Ω→finiteRelabel n, (∀ n,Measurable (e n)) ∧
      ∀ᵐ ω ∂μ, ∀ m, ∀ᶠ n in atTop, originalUnmarkedPatch c root gaps arr S r n ω m (e n ω) := by
  let Q := originalUnmarkedPatch c root gaps arr S r
  refine ⟨stablePatch finiteRelabel defaultFiniteRelabel Q, ?_, ?_⟩
  · intro n
    apply stablePatch_measurable
    intro k m e
    exact matchedPrefix_measurable (fun j ω => actualFinitePatch c root S r k j ω)
      (actualLimitPatch gaps arr S r)
      (fun j => actual_finite_patch_measurable c root S r k j (hroot k) (hc k))
      (fun j => measurable_pwitCostPatch gaps arr (S j) (r j) [] hg)
      e (root k) [] (by
        have h : {ω | e (root k ω)=[]} =
            ⋃ v : vertexAt k, ⋃ _ : e v=[], {ω | root k ω=v} := by
          ext ω
          simp only [mem_iUnion,mem_setOf_eq]
          exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,h'⟩ => h'.symm ▸ h⟩
        rw [h]
        exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => hroot k v) m
  · apply stablePatch_eventual (hMatch := hPrior)
    intro n ω k k' e h h'
    exact matchedPrefix_mono _ _ _ _ _ h h'
end MakWindow
