import BrownianSpanUpper
open Set Filter Topology Finset
namespace BrownianSpan

noncomputable def disjoint_gaps_embedding {ι : Type*} {W : ℝ→ℝ} {n : ℕ}
    (F : Finset (CellIdx n)) (hF : CoversLags W 0 F)
    (l r : ι→Lag)
    (hLen : ∀ i, invScale n < (r i:ℝ)-(l i:ℝ))
    (hDis : Pairwise (fun i j => Disjoint (Ioo (l i:ℝ) (r i:ℝ)) (Ioo (l j:ℝ) (r j:ℝ))))
    (hbd : ∀ i, (l i:ℝ)=0 ∨ l i∈frontier (spanSet W)) :
    ι ↪ Option {k // k∈F} := by
  classical
  have sep {i j : ι} (hij : i≠j) (hle : (l i:ℝ)≤(l j:ℝ)) :
      invScale n < (l j:ℝ)-(l i:ℝ) := by
    have hge : (r i:ℝ)≤(l j:ℝ) := by
      by_contra! hn
      have hrr := hLen j
      have hh : (l j:ℝ)<min (r i:ℝ) (r j:ℝ) :=
        lt_min hn (by linarith [invScale_pos n])
      let t := ((l j:ℝ)+min (r i:ℝ) (r j:ℝ))/2
      have ht1 : t∈Ioo (l i:ℝ) (r i:ℝ) := ⟨by dsimp [t]; linarith,
        by dsimp [t]; linarith [min_le_left (r i:ℝ) (r j:ℝ)]⟩
      have ht2 : t∈Ioo (l j:ℝ) (r j:ℝ) := ⟨by dsimp [t]; linarith,
        by dsimp [t]; linarith [min_le_right (r i:ℝ) (r j:ℝ)]⟩
      exact (Set.disjoint_left.1 (hDis hij)) ht1 ht2
    linarith [hLen i]
  have sep' {i j : ι} (hn : i≠j) : invScale n < |(l i:ℝ)-(l j:ℝ)| := by
    rcases le_total (l i:ℝ) (l j:ℝ) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith [sep hn h]
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact sep hn.symm h
  let hK : ∀ i : ι, ¬ (l i:ℝ)=0 → ∃ k∈F, (l i:ℝ)∈cell k :=
    fun i hi => hF _ ((hbd i).resolve_left hi) (l i).property.1
  let f (i : ι) : Option {k // k∈F} :=
    if h : (l i:ℝ)=0 then none else some ⟨(hK i h).choose,(hK i h).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro i j hh
    by_contra! hij
    have hs := sep' hij
    by_cases hi : (l i:ℝ)=0 <;> by_cases hj : (l j:ℝ)=0
    · simp [hi,hj,not_lt_of_ge (invScale_pos n).le] at hs
    · simp only [f,dif_pos hi,dif_neg hj] at hh; contradiction
    · simp only [f,dif_neg hi,dif_pos hj] at hh; contradiction
    · have hh' : (hK i hi).choose=(hK j hj).choose := by
        simpa only [f,dif_neg hi,dif_neg hj,Option.some.injEq,Subtype.mk.injEq] using hh
      have hmi := (hK i hi).choose_spec.2
      have hmj := (hK j hj).choose_spec.2
      rw [← hh'] at hmj
      exact (not_lt_of_ge (cell_separation hmi hmj)) hs
  exact ⟨f,hf⟩
end BrownianSpan
