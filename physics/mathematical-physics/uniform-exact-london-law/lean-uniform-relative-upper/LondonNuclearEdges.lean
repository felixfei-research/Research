import LondonTwoGrid
open Set Filter Finset Metric
open scoped BigOperators Topology
namespace LondonUniform
noncomputable section
variable {I : Type*} [LinearOrder I]

def edges (F : Finset I) : Finset (I×I) := (F.product F).filter (fun e => e.1<e.2)

def wPair (x : I→E3) (k : ℕ) (e : I×I) : ℝ := ((dist (x e.1) (x e.2))^k)⁻¹

def W6 (F : Finset I) (x : I→E3) := ∑ e∈edges F,wPair x 6 e

theorem W6_nonnegative (F : Finset I) (x : I→E3) : 0≤W6 F x :=
  sum_nonneg fun _ _ => inv_nonneg.2 (pow_nonneg dist_nonneg _)

theorem double_pair_weight (F : Finset I) (x : I→E3) :
    (∑ i∈F,∑ j∈F,wPair x 6 (i,j)) = 2*W6 F x := by
  classical
  let P := F.product F
  let less := edges F
  let more := less.map (Equiv.prodComm I I).toEmbedding
  let equal := P.filter (fun e => e.1=e.2)
  have hP : P = (less ∪ more) ∪ equal := by
    ext ⟨i,j⟩
    have hEither : (i,j)∈P ↔ i∈F ∧ j∈F := Finset.mem_product
    rw [hEither,Finset.mem_union,Finset.mem_union]
    constructor
    · rintro ⟨hi,hj⟩
      rcases lt_trichotomy i j with h|h|h
      · exact Or.inl (Or.inl (mem_filter.2 ⟨Finset.mem_product.2 ⟨hi,hj⟩,h⟩))
      · exact Or.inr (mem_filter.2 ⟨Finset.mem_product.2 ⟨hi,hj⟩,h⟩)
      · exact Or.inl (Or.inr (Finset.mem_map.2
          ⟨(j,i),mem_filter.2 ⟨Finset.mem_product.2 ⟨hj,hi⟩,h⟩,rfl⟩))
    · rintro ((h|h)|h)
      · exact Finset.mem_product.1 (mem_filter.1 h).1
      · obtain ⟨⟨k,l⟩,hk,hh⟩ := Finset.mem_map.1 h
        change (l,k) = (i,j) at hh
        cases hh
        exact (and_comm.1 (Finset.mem_product.1 (mem_filter.1 hk).1))
      · exact Finset.mem_product.1 (mem_filter.1 h).1
  have hD : Disjoint less more := by
    rw [Finset.disjoint_left]
    intro e hE hM
    obtain ⟨p,hp,hpe⟩ := Finset.mem_map.1 hM
    have h₁ := (mem_filter.1 hp).2
    have h₂ := (mem_filter.1 hE).2
    subst e
    exact (not_lt_of_ge h₁.le) h₂
  have hD' : Disjoint (less ∪ more) equal := by
    rw [Finset.disjoint_left]
    intro e hE hEq
    have he := (mem_filter.1 hEq).2
    rcases mem_union.1 hE with hl|hm
    · exact ((mem_filter.1 hl).2.ne he)
    · obtain ⟨p,hp,hpe⟩ := Finset.mem_map.1 hm
      subst e
      exact ((mem_filter.1 hp).2.ne he.symm)
  have hZ : ∑ e∈equal,wPair x 6 e = 0 := by
    apply sum_eq_zero
    intro e he
    rw [wPair,(mem_filter.1 he).2,dist_self,zero_pow (by decide), inv_zero]
  have hM : ∑ e∈more,wPair x 6 e = W6 F x := by
    unfold more W6
    rw [sum_map]
    apply sum_congr rfl
    intro e _
    change ((dist (x e.2) (x e.1))^6)⁻¹ = ((dist (x e.1) (x e.2))^6)⁻¹
    rw [dist_comm]
  have hsum : (∑ e∈P,wPair x 6 e) = ∑ i∈F,∑ j∈F,wPair x 6 (i,j) := sum_product F F _
  rw [← hsum,hP,sum_union hD',sum_union hD,hZ,hM]
  change W6 F x + W6 F x + 0 = _
  ring

theorem nearest_site_distances (F : Finset I) (x : I→E3) (R : ℝ) (hR : 0<R)
    (hN : 2≤F.card)
    (hSep : ∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j)) :
    ∃ s : I→ℝ,
      (∀ i,0<s i) ∧ (∀ i∈F,R≤s i) ∧
      (∀ i∈F,∀ j∈F,i≠j → s i≤dist (x i) (x j)) ∧
      (∑ i∈F,((s i)^6)⁻¹)≤2*W6 F x := by
  classical
  have hErase i (hi : i∈F) : (F.erase i).Nonempty := by
    apply Finset.card_pos.1
    rw [card_erase_of_mem hi]
    omega
  have hMin i (hi : i∈F) :
      ∃ j∈F.erase i,∀ l∈F.erase i,dist (x i) (x j) ≤ dist (x i) (x l) :=
    exists_min_image (F.erase i) (fun j => dist (x i) (x j)) (hErase i hi)
  let n (i : I) := if hi:i∈F then Classical.choose (hMin i hi) else i
  have hn (i : I) (hi : i∈F) : n i∈F.erase i ∧
      ∀ l∈F.erase i,dist (x i) (x (n i)) ≤ dist (x i) (x l) := by
    unfold n
    rw [dif_pos hi]
    exact Classical.choose_spec (hMin i hi)
  let s (i : I) := if i∈F then dist (x i) (x (n i)) else R
  have hsR i (hi : i∈F) : R≤s i := by
    simp only [s,if_pos hi]
    have h := mem_erase.1 (hn i hi).1
    exact hSep i hi (n i) h.2 h.1.symm
  refine ⟨s,?_ ,hsR,?_,?_⟩
  · intro i
    by_cases hi:i∈F
    · exact hR.trans_le (hsR i hi)
    · simpa [s,hi] using hR
  · intro i hi j hj hij
    simp only [s,if_pos hi]
    exact (hn i hi).2 j (mem_erase.2 ⟨hij.symm,hj⟩)
  · rw [← double_pair_weight F x]
    apply sum_le_sum
    intro i hi
    simp only [s,if_pos hi]
    exact single_le_sum (f:=fun j => wPair x 6 (i,j))
      (fun _ _ => by unfold wPair; positivity) (mem_erase.1 (hn i hi).1).2

#print axioms double_pair_weight
#print axioms nearest_site_distances
end
end LondonUniform
