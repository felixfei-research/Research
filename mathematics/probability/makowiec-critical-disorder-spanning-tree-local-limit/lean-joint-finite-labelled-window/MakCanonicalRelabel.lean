import MakDiagonalPatch

open Filter MeasureTheory Set
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def choosePatch {X : Type*} [Encodable X] (fallback : X)
    (P : Ω → X → Prop) (ω : Ω) : X := by
  classical
  let corresponds : Ω → ℕ → Prop := fun a k =>
    ∃ x : X, Encodable.decode (α := X) k = some x ∧ P a x
  exact (Encodable.decode (α := X) (firstGood corresponds ω - 1)).getD fallback

theorem choosePatch_spec {X : Type*} [Encodable X] (fallback : X)
    (P : Ω → X → Prop) (ω : Ω) (h : ∃ x, P ω x) : P ω (choosePatch fallback P ω) := by
  classical
  obtain ⟨x,hx⟩ := h
  let corresponds : Ω → ℕ → Prop := fun a k =>
    ∃ x : X, Encodable.decode (α := X) k = some x ∧ P a x
  have h' : ∃ k, corresponds ω k := ⟨Encodable.encode x,x,Encodable.encodek x,hx⟩
  obtain ⟨y,hy,hy'⟩ := firstGood_spec corresponds ω h'
  unfold choosePatch
  change P ω ((Encodable.decode (α := X) (firstGood corresponds ω-1)).getD fallback)
  rw [hy]
  exact hy'

theorem choosePatch_measurable {X : Type*} [Encodable X] [MeasurableSpace X] (fallback : X)
    (P : Ω → X → Prop) (hm : ∀ x, MeasurableSet {ω | P ω x}) :
    Measurable (choosePatch fallback P) := by
  classical
  let corresponds : Ω → ℕ → Prop := fun a k =>
    ∃ x : X, Encodable.decode (α := X) k = some x ∧ P a x
  have hC (k) : MeasurableSet {ω | corresponds ω k} := by
    have he : {ω | corresponds ω k} =
      ⋃ x : X, ⋃ _ : Encodable.decode (α := X) k = some x, {ω | P ω x} := by
          ext ω; simp [corresponds]
    rw [he]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => hm x
  exact (measurable_of_countable (fun k : ℕ =>
    (Encodable.decode (α := X) (k-1)).getD fallback)).comp (firstGood_measurable corresponds hC)

noncomputable def stablePatch (X : ℕ → Type*) [∀ n, Encodable (X n)]
    (fallback : ∀ n, X n) (Q : ∀ n, Ω → ℕ → X n → Prop) (n : ℕ) (ω : Ω) : X n :=
  choosePatch (fallback n) (fun a x =>
    Q n a (matchedLevel (fun n a k => ∃ x, Q n a k x) n a) x) ω

/-- A single measurable sequence of relabellings works for all the
countably many cutoff charts. The only input is eventual finite-patch
existence from the classical unmarked Skorokhod coupling. -/
theorem stablePatch_eventual (X : ℕ → Type*) [∀ n, Encodable (X n)]
    (μ : Measure Ω) (fallback : ∀ n, X n) (Q : ∀ n, Ω → ℕ → X n → Prop)
    (hMono : ∀ n ω k k' x, k≤k' → Q n ω k' x → Q n ω k x)
    (hMatch : ∀ k, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∃ x, Q n ω k x) :
    ∀ᵐ ω ∂μ, ∀ k, ∀ᶠ n in atTop, Q n ω k (stablePatch X fallback Q n ω) := by
  have ht := ae_all_iff.mpr hMatch
  filter_upwards [ht] with ω hω
  intro k
  filter_upwards [hω k,eventually_ge_atTop k] with n hn hn'
  let P : ℕ → Ω → ℕ → Prop := fun n a k => ∃ x, Q n a k x
  have hLevel := matchedLevel_ge P hn' hn
  have hOwn := matchedLevel_valid P ⟨k,hn',hn⟩
  exact hMono n ω k _ _ hLevel (choosePatch_spec _ _ _ hOwn)

theorem stablePatch_measurable (X : ℕ → Type*) [∀ n, Encodable (X n)]
    [∀ n, MeasurableSpace (X n)]
    (fallback : ∀ n, X n) (Q : ∀ n, Ω → ℕ → X n → Prop)
    (hQ : ∀ n k x, MeasurableSet {ω | Q n ω k x}) (n : ℕ) :
    Measurable (stablePatch X fallback Q n) := by
  let P : ℕ → Ω → ℕ → Prop := fun n a k => ∃ x, Q n a k x
  have hP (n k) : MeasurableSet {ω | P n ω k} := by
    change MeasurableSet {ω | ∃ x, Q n ω k x}
    simpa only [Set.iUnion_setOf] using MeasurableSet.iUnion (hQ n k)
  have hL := matchedLevel_measurable P hP n
  unfold stablePatch
  apply choosePatch_measurable (fallback n)
  intro x
  have he : {ω | Q n ω (matchedLevel P n ω) x} =
      ⋃ k : ℕ, ((matchedLevel P n) ⁻¹' {k}) ∩ {ω | Q n ω k x} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,h,h'⟩ => h.symm ▸ h'⟩
  rw [he]
  exact MeasurableSet.iUnion (fun k => (hL (measurableSet_singleton k)).inter (hQ n k x))

end MakWindow
