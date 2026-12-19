import MakPatchChoice
import MakObservedPolynomials
open Filter MeasureTheory Set Finset
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Largest requested finite patch at time n, using only tests m≤n. Stage zero
is defined even before any physical patch matches. -/
noncomputable def matchedLevel (P : ℕ → Ω → ℕ → Prop) (n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact ((range (n+1)).filter (fun k => P n ω k)).sup id

theorem matchedLevel_ge (P : ℕ → Ω → ℕ → Prop) {n k : ℕ} {ω : Ω}
    (hk : k≤n) (h : P n ω k) : k≤matchedLevel P n ω := by
  classical
  apply le_sup (f := id)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),h⟩

theorem matchedLevel_tendsto (μ : Measure Ω) (P : ℕ → Ω → ℕ → Prop)
    (h : ∀ k, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, P n ω k) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => matchedLevel P n ω) atTop atTop := by
  have hh := ae_all_iff.mpr h
  filter_upwards [hh] with ω hω
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hω k,eventually_ge_atTop k] with n hn hn'
  exact matchedLevel_ge P hn' hn

theorem matchedLevel_valid (P : ℕ → Ω → ℕ → Prop) {n : ℕ} {ω : Ω}
    (h : ∃ k≤n, P n ω k) : P n ω (matchedLevel P n ω) := by
  classical
  let S := (range (n+1)).filter (fun k => P n ω k)
  obtain ⟨k,hk,hP⟩ := h
  have hs : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),hP⟩⟩
  have he : matchedLevel P n ω = S.max' hs := by
    change S.sup id = S.max' hs
    apply le_antisymm
    · exact (Finset.sup_le_iff (s := S) (f := (id : ℕ→ℕ))).2 (fun j hj => le_max' _ _ hj)
    · exact le_sup (s := S) (f := (id : ℕ→ℕ)) (max'_mem _ _)
  rw [he]
  exact (mem_filter.mp (max'_mem S hs)).2

theorem matchedLevel_measurable
    (P : ℕ → Ω → ℕ → Prop) (hM : ∀ n k, MeasurableSet {ω | P n ω k}) (n : ℕ) :
    Measurable (matchedLevel P n) := by
  classical
  apply measurable_to_countable'
  intro k
  have he : (matchedLevel P n) ⁻¹' {k} =
    ⋃ S : Finset ℕ, ⋃ _ : S⊆range (n+1) ∧ S.sup id=k,
        ⋂ j∈range (n+1), if j∈S then {ω | P n ω j} else {ω | ¬P n ω j} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_iUnion,mem_iInter]
    constructor
    · intro hh
      let S := (range (n+1)).filter (fun j => P n ω j)
      have hS (j) (hj : j∈range (n+1)) : ω∈
          (if j∈S then {ω | P n ω j} else {ω | ¬P n ω j}) := by
        by_cases hp : P n ω j <;> simp [S,hj,hp]
      exact ⟨S,⟨⟨filter_subset _ _,hh⟩,hS⟩⟩
    · rintro ⟨S,⟨hSub,heq⟩,hS⟩
      have he : (range (n+1)).filter (fun j => P n ω j) = S := by
        ext j
        by_cases hj : j∈range (n+1)
        · have H := hS j hj
          by_cases hs : j∈S <;> simp [hs] at H <;> simp [hj,hs,H]
        · have hs : j∉S := fun hs => hj (hSub hs)
          simp [hj,hs]
      change ((range (n+1)).filter (fun j => P n ω j)).sup id=k
      rwa [he]
  rw [he]
  apply MeasurableSet.iUnion <;> intro S <;>
    apply MeasurableSet.iUnion <;> intro h <;>
    apply MeasurableSet.iInter <;> intro j <;>
    apply MeasurableSet.iInter <;> intro hj <;>
    split_ifs
  all_goals first | exact hM n j | exact (hM n j).compl

end MakWindow
