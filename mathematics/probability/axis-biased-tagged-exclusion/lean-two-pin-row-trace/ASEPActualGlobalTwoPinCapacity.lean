import ASEPActualTwoPinCounting
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def globalExchangeEnergy (n:ℕ) (h:Finset Site→ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' e: (Site×Site)×Finset Site,
    if neighbor e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal ((h e.2-h (swapSet e.1.1 e.1.2 e.2))^2) else 0

theorem finite_le_global (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) :
    ENNReal.ofReal (exchangeEnergy V n h)≤globalExchangeEnergy n h := by
  classical
  rw [exchangeEnergy,ENNReal.ofReal_sum_of_nonneg (fun a ha=>Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun B _=>sq_nonneg (h B-h (swapSet _ _ B)))]
  unfold globalExchangeEnergy
  apply le_trans _ (ENNReal.sum_le_tsum ((adjPairs V).product (V.powersetCard n)))
  change _≤∑ e∈(adjPairs V) ×ˢ (V.powersetCard n), _
  rw [Finset.sum_product]
  apply Finset.sum_le_sum; intro a ha
  apply Finset.sum_le_sum; intro B hB
  have hn := (Finset.mem_filter.mp ha).2
  have hc := (Finset.mem_powersetCard.mp hB).2
  simp [hn,hc]

def boundarySites (a b:Site) (N:ℕ) : Finset Site :=
  (edges N).biUnion (fun e=>{(pos a b e.2.1).1,(pos a b e.2.1).2,
    (pos a b (inc e.2.1 e.2.2)).1,(pos a b (inc e.2.1 e.2.2)).2})

theorem boundarySites_cover (a b:Site) (N:ℕ) (e:Σ k:ℕ, Σ _ : X4, Fin 4) (he:e∈edges N) :
    (pos a b e.2.1).1∈boundarySites a b N ∧ (pos a b e.2.1).2∈boundarySites a b N ∧
    (pos a b (inc e.2.1 e.2.2)).1∈boundarySites a b N ∧ (pos a b (inc e.2.1 e.2.2)).2∈boundarySites a b N := by
  unfold boundarySites
  constructor
  · exact Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
  constructor
  · exact Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
  constructor
  · exact Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨e,he,by simp⟩

/-- Actual global finite-support two-pin estimate on unordered n-point clouds in the full square lattice. -/
theorem actualTwoPinGlobal (n:ℕ) (h:Finset Site→ℝ) (S:Finset (Finset Site))
    (hcard:∀ B∈S,B.card=n) (hsupp:∀ B∉S,h B=0) (a b:Site) (hab:a≠b) :
    ENNReal.ofReal (∑ B∈S, if a∈B ∧ b∈B then (h B)^2 else 0)≤
      12*((n-1:ℕ):ℝ≥0∞)*globalExchangeEnergy n h := by
  classical
  let W:=S.biUnion id
  have hf : (pos a b ⁻¹' (↑(W.product W):Set PairSite)).Finite :=
    Set.Finite.preimage (pos_inj a b).injOn (W.product W).finite_toSet
  let F:=hf.toFinset
  let N:=F.sup lev+1
  let V:=W∪boundarySites a b N
  have hW : ∀ B∈S,B⊆V := by
    intro B hB x hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨B,hB,hx⟩))
  have hz : ∀ z∈shell N,marginal V n h (pos a b z)=0 := by
    intro z hz
    unfold marginal
    have he : ∑ B∈V.powersetCard n,(coeffVector h (pos a b z).1 (pos a b z).2 B)^2=0 := by
      apply Finset.sum_eq_zero;intro B hB
      unfold coeffVector
      split_ifs with hp
      · by_cases hS:B∈S
        · have hxW:(pos a b z).1∈W:=Finset.mem_biUnion.mpr ⟨B,hS,hp.1⟩
          have hyW:(pos a b z).2∈W:=Finset.mem_biUnion.mpr ⟨B,hS,hp.2⟩
          have hF:z∈F:=hf.mem_toFinset.mpr (Finset.mem_product.mpr ⟨hxW,hyW⟩)
          have hl:lev z≤F.sup lev:=Finset.le_sup hF
          have hlev:lev z=N:=(mem_shell z N).mp hz
          exact (by omega : False).elim
        · rw [hsupp B hS]; norm_num
      · norm_num
    rw [he,Real.sqrt_zero]
  have hV : ∀ e∈edges N, let p:=pos a b e.2.1; let q:=pos a b (inc e.2.1 e.2.2);
      p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V := by
    intro e he
    have hcov:=boundarySites_cover a b N e he
    exact ⟨Finset.mem_union.mpr (Or.inr hcov.1),Finset.mem_union.mpr (Or.inr hcov.2.1),
      Finset.mem_union.mpr (Or.inr hcov.2.2.1),Finset.mem_union.mpr (Or.inr hcov.2.2.2)⟩
  have hc:=actualTwoPinFinite V n h a b hab N hz hV
  have hh : (∑ B∈S, if a∈B ∧ b∈B then (h B)^2 else 0)=∑ B∈V.powersetCard n, if a∈B ∧ b∈B then (h B)^2 else 0 := by
    apply Finset.sum_subset (fun B hB=>Finset.mem_powersetCard.mpr ⟨hW B hB,hcard B hB⟩)
    intro B hB hBS; rw [hsupp B hBS]; split_ifs <;> norm_num
  rw [←hh] at hc
  apply (ENNReal.ofReal_le_ofReal hc).trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_natCast]
  norm_num
  exact mul_le_mul_left' (finite_le_global V n h) _

#print axioms finite_le_global
#print axioms actualTwoPinGlobal
end
end ASEPTwoPin
