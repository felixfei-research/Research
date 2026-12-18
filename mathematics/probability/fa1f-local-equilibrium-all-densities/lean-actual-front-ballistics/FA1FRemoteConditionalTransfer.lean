import FA1FRemoteConditionalPair
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

lemma setBit_append_right {j l : ℕ} (i : Fin (l+1)) (s : Bool)
    (a : FiniteState j) (u : FiniteState l) :
    setBit (m:=j+l) (Fin.natAdd j i) s (Fin.append a u)=Fin.append a (setBit i s u) := by
  funext x
  refine Fin.succAboveCases (n:=j+l) (Fin.natAdd j i) ?_ (fun k => ?_) x
  · rw [setBit_apply_same,Fin.append_right,setBit_apply_same]
  · rw [setBit_apply_succAbove]
    refine Fin.addCases (m:=j) (n:=l) (fun h => ?_) (fun h => ?_) k
    · rw [Fin.append_left]
      have E : (Fin.natAdd j i).succAbove (Fin.castAdd l h) = Fin.castAdd (l+1) h := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by have hh := h.isLt; change h.val < j+i.val; omega)]
        rfl
      rw [E,Fin.append_left]
    · rw [Fin.append_right]
      have E : (Fin.natAdd j i).succAbove (Fin.natAdd j h) = Fin.natAdd j (i.succAbove h) := by
        by_cases H : h.castSucc < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ H]
          rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.add_lt_add_left H j)]
          rfl
        · have H' : i≤h.castSucc := le_of_not_gt H
          rw [Fin.succAbove_of_le_castSucc _ _ H']
          rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.add_le_add_left H' j)]
          rfl
      rw [E,Fin.append_right,setBit_apply_succAbove]

lemma block_internal_legal_actual {j l : ℕ} (i : Fin (l+1))
    (a : FiniteState j) (u : FiniteState l) (r : Bool)
    (h : blockEnabled (setBit i false u) i) :
    insideLegal (Fin.natAdd j i).castSucc (Fin.snoc (Fin.append a u) r)=true := by
  obtain ⟨k,hrel,hval⟩ := h
  unfold insideLegal
  rw [setBit_castSucc_extend,setBit_append_right]
  let z : FiniteState (j+l+1) := Fin.append (m:=j) (n:=l+1) a (setBit i false u)
  let y := extendState ((j+l+1)+1) (@Fin.snoc (j+l+1) (fun _=>Bool) z r)
  have H : y (j+k.val)=true := by
    have H1 : j+k.val < (j+l+1)+1 := by have := k.isLt; omega
    unfold y extendState
    rw [dif_pos H1]
    change (@Fin.snoc (j+l+1) (fun _=>Bool) z r) (@Fin.natAdd (l+1) j k).castSucc=true
    rw [Fin.snoc_castSucc]
    exact (Fin.append_right a (setBit i false u) k).trans hval
  change legal y (j+i.val)=true
  unfold legal
  rcases hrel with hL | hR
  · rw [show j+i.val-1=j+k.val by omega,H]
    simp
  · rw [show j+i.val+1=j+k.val by omega,H]
    simp

def remote_oriented_energy {l : ℕ} (i : Fin (l+1)) (q : ℝ)
    (π : FiniteState (l+1) → ℝ) : ℝ := by
  classical
  exact ∑ u : FiniteState l, if blockEnabled (setBit i false u) i then
    (π (setBit i false u)*prefixReference q (setBit i true u) -
      π (setBit i true u)*prefixReference q (setBit i false u))^2 else 0

lemma remote_oriented_site_comparison {j l : ℕ} (i : Fin (l+1)) {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (hρ : StationaryFront q ρ) :
    (∑ a : FiniteState j,prefixLaw ρ a*remote_oriented_energy i q
      (remoteConditional ρ a)) ≤
    trueInteriorDissipation (Fin.natAdd j i).castSucc q ρ := by
  classical
  let g : FiniteState (j+l+1) → ℝ := fun v =>
    if insideLegal (Fin.natAdd j i).castSucc v then
      flowEntropy (q*prefixLaw ρ (setBit (Fin.natAdd j i).castSucc false v))
        ((1-q)*prefixLaw ρ (setBit (Fin.natAdd j i).castSucc true v))
    else 0
  change _ ≤ ∑ v,g v
  rw [sum_endChart g, sum_appendChart (fun v => ∑ r : Bool, g (Fin.snoc v r))]
  unfold remote_oriented_energy
  dsimp only [g]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split
  · rename_i H
    simp only [block_internal_legal_actual i a u _ H,↓reduceIte,
      setBit_castSucc_extend,setBit_append_right]
    exact remoteConditional_pair_flow_le i a u hq hQ ρ hρ
  · simp only [mul_zero]
    apply Finset.sum_nonneg
    intro r _
    split
    · exact flowEntropy_nonneg (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
        (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
    · exact le_rfl

#print axioms remote_oriented_site_comparison
end FA1FFront
