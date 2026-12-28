import ASEPActualPairEnergyBound
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section

def swapSet (x y:Site) (B:Finset Site) : Finset Site := B.map (Equiv.swap x y).toEmbedding

theorem swapSet_inv (x y:Site) (B:Finset Site) : swapSet x y (swapSet x y B)=B := by
  ext z
  simp only [swapSet,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,rfl⟩
    simpa using hb
  · intro hz
    exact ⟨Equiv.swap x y z,⟨z,hz,rfl⟩,by simp⟩

theorem swapSet_mem (x y z:Site) (B:Finset Site) : z∈swapSet x y B ↔ Equiv.swap x y z∈B := by
  simp only [swapSet,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa using ha
  · intro h
    exact ⟨Equiv.swap x y z,h,by simp⟩

theorem swapSet_card (x y:Site) (B:Finset Site) : (swapSet x y B).card=B.card := by simp [swapSet]

theorem swapSet_subset (V:Finset Site) (x y:Site) (hx:x∈V) (hy:y∈V) (B:Finset Site) (h:B⊆V) : swapSet x y B⊆V := by
  intro z hz
  have hz' := (swapSet_mem x y z B).mp hz
  by_cases hc:z=x
  · simpa [hc] using hx
  · by_cases hd:z=y
    · simpa [hd] using hy
    · exact h (by simpa [Equiv.swap_apply_of_ne_of_ne hc hd] using hz')

theorem swapSet_cloud (V:Finset Site) (n:ℕ) (x y:Site) (hx:x∈V) (hy:y∈V) (B:Finset Site) (h:B∈V.powersetCard n) :
    swapSet x y B∈V.powersetCard n := by
  obtain ⟨hs,hc⟩:=Finset.mem_powersetCard.mp h
  exact Finset.mem_powersetCard.mpr ⟨swapSet_subset V x y hx hy B hs, (swapSet_card x y B).trans hc⟩

theorem sumCloudSwap (V:Finset Site) (n:ℕ) (x y:Site) (hx:x∈V) (hy:y∈V) (F:Finset Site→ℝ) :
    ∑ B∈V.powersetCard n, F (swapSet x y B)=∑ B∈V.powersetCard n, F B := by
  apply Finset.sum_bij' (fun B _=>swapSet x y B) (fun B _=>swapSet x y B)
  · exact fun B h=>swapSet_cloud V n x y hx hy B h
  · exact fun B h=>swapSet_cloud V n x y hx hy B h
  · exact fun B _=>swapSet_inv x y B
  · exact fun B _=>swapSet_inv x y B
  · intros; rfl

theorem sqrt_norm_difference {α:Type*} (S:Finset α) (f g:α→ℝ) :
    (Real.sqrt (∑ i∈S,f i^2)-Real.sqrt (∑ i∈S,g i^2))^2≤∑ i∈S,(f i-g i)^2 := by
  let A:=∑ i∈S,f i^2
  let B:=∑ i∈S,g i^2
  let C:=∑ i∈S,f i*g i
  have ha:0≤A:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hb:0≤B:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hcs:C^2≤A*B:=Finset.sum_mul_sq_le_sq_mul_sq S f g
  have hbound:C≤Real.sqrt A*Real.sqrt B:=by
    by_cases hc:0≤C
    · apply (sq_le_sq₀ hc (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rwa [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
    · exact le_trans (le_of_not_ge hc) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have heq : ∑ i∈S,(f i-g i)^2=A+B-2*C:=by
    simp only [A,B,C,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i hi; ring
  rw [heq]
  change (Real.sqrt A-Real.sqrt B)^2≤A+B-2*C
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb]

def coeffVector (h:Finset Site→ℝ) (x y:Site) (B:Finset Site) : ℝ := if x∈B ∧ y∈B then h B else 0

def marginal (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) (p:PairSite) : ℝ :=
  Real.sqrt (∑ B∈V.powersetCard n, (coeffVector h p.1 p.2 B)^2)

theorem marginal_symm (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) (x y:Site) : marginal V n h (x,y)=marginal V n h (y,x) := by
  simp only [marginal,coeffVector,and_comm]

theorem coeffVector_swap (h:Finset Site→ℝ) (x x' y:Site) (hyx:y≠x) (hyx':y≠x') (B:Finset Site) :
    coeffVector h x' y (swapSet x x' B)=if x∈B ∧ y∈B then h (swapSet x x' B) else 0 := by
  simp [coeffVector,swapSet_mem,Equiv.swap_apply_of_ne_of_ne hyx hyx']

theorem marginal_exchange (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) (x x' y:Site)
    (hx:x∈V) (hx':x'∈V) (hyx:y≠x) (hyx':y≠x') :
    (marginal V n h (x,y)-marginal V n h (x',y))^2≤
    ∑ B∈V.powersetCard n, if x∈B ∧ y∈B then (h B-h (swapSet x x' B))^2 else 0 := by
  have he := sumCloudSwap V n x x' hx hx' (fun B=>(coeffVector h x' y B)^2)
  have hn:=sqrt_norm_difference (V.powersetCard n) (coeffVector h x y) (fun B=>coeffVector h x' y (swapSet x x' B))
  rw [he] at hn
  apply hn.trans
  apply Finset.sum_le_sum
  intro B hB
  rw [coeffVector_swap h x x' y hyx hyx']
  unfold coeffVector
  split_ifs <;> simp_all

#print axioms swapSet_inv
#print axioms sumCloudSwap
#print axioms sqrt_norm_difference
#print axioms marginal_exchange
end
end ASEPTwoPin
