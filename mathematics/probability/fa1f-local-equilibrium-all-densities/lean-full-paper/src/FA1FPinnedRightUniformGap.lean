import FA1FPinnedEdgeComparison
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem localSites_overlap_bound (k ℓ : ℕ) (a : Fin k→ℝ) (ha : ∀ i,0≤a i) :
    (∑ j∈Finset.range k,∑ i∈localSites k j ℓ,a i)≤(ℓ:ℝ)*∑ i,a i := by
  unfold localSites
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have H (i : Fin k) :
      (∑ j∈Finset.range k,if j ≤ i.val ∧ i.val<j+ℓ then a i else 0)≤(ℓ:ℝ)*a i := by
    rw [←Finset.sum_filter (fun j=>j ≤ i.val ∧ i.val<j+ℓ),Finset.sum_const,nsmul_eq_mul]
    have C : ((Finset.range k).filter (fun j=>j ≤ i.val ∧ i.val<j+ℓ)).card≤ℓ := by
      have E : ((Finset.range k).filter (fun j=>j ≤ i.val ∧ i.val<j+ℓ)).card ≤ (Finset.range ℓ).card := by
        apply Finset.card_le_card_of_injOn (fun j=>i.val-j)
        · intro j hj
          have hj' := Finset.mem_filter.mp hj
          exact Finset.mem_range.mpr (by change i.val-j<ℓ;omega)
        · intro j hj l hl Heq
          have hj' := (Finset.mem_filter.mp hj).2
          have hl' := (Finset.mem_filter.mp hl).2
          change i.val-j=i.val-l at Heq
          omega
      simpa using E
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast C) (ha i)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>H i

theorem pinned_right_uniform_gap {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ C : ℝ,0<C ∧ ∀ k (f : (Fin k→Bool)→ℝ),
      weightedVariance (productWeight (spinWeight q) k) f≤C*∑ i,pinnedEdgeMean q f i := by
  obtain ⟨ℓ,hℓ,H⟩ := uniform_window_gap hq hQ
  let D := (2*(ℓ:ℝ)+1)^2*(pinMinWeight q^ℓ)⁻¹
  have D0 : 0<D := mul_pos (sq_pos_of_pos (by positivity)) (inv_pos.mpr (pow_pos (pinMinWeight_pos hq hQ) _))
  refine ⟨4*D*(ℓ:ℝ), by positivity,fun k f=>?_⟩
  have P := H k f
  have Q := Finset.sum_le_sum (s:=Finset.range k) (fun j hj=>goodWindowEnergy_edge_mean_bound hq hQ (Finset.mem_range.mp hj) hℓ f)
  change (∑ j∈Finset.range k,goodWindowEnergy q ℓ j f)≤
    ∑ j∈Finset.range k,D*∑ i∈localSites k j ℓ,pinnedEdgeMean q f i at Q
  rw [←Finset.mul_sum] at Q
  have R := localSites_overlap_bound k ℓ (pinnedEdgeMean q f) (pinnedEdgeMean_nonneg hq.le hQ.le f)
  have K := mul_le_mul_of_nonneg_left R D0.le
  calc
    _ ≤ _ := P
    _ ≤ 4*(D*(ℓ:ℝ)*∑ i,pinnedEdgeMean q f i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Q.trans (by convert K using 1 <;> ring)
    _ = _ := by ring

#print axioms localSites_overlap_bound
#print axioms pinned_right_uniform_gap
end FA1FLine
