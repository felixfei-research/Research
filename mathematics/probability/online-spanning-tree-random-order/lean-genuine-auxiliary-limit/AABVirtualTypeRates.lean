import AABAdaptiveEligibleRates
import AABDrift

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 2000000

variable {B : Type*} [Fintype B] {n K : ℕ}

def blockMembers (b : Fin n → B) (j : B) : Finset (Fin n) := univ.filter (fun x => b x = j)
def smallBlocks (b : Fin n → B) (i : Fin K) : Finset B :=
  univ.filter (fun j => (blockMembers b j).card = i.val+1)
def smallClass (b : Fin n → B) (i : Fin K) : Finset (Fin n) :=
  univ.filter (fun x => (blockMembers b (b x)).card = i.val+1)
def giantClass (b : Fin n → B) (K : ℕ) : Finset (Fin n) :=
  univ.filter (fun x => K < (blockMembers b (b x)).card)
def virtualState (b : Fin n → B) (K : ℕ) (i : Fin K) : ℝ :=
  (smallBlocks b i).card/n

theorem smallClass_exact_card (b : Fin n → B) (i : Fin K) :
    (smallClass b i).card = (i.val+1)*(smallBlocks b i).card := by
  have hm : (smallClass b i : Set (Fin n)).MapsTo b (smallBlocks b i) := by
    intro x hx
    simp only [Finset.mem_coe,smallClass,smallBlocks,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact hx
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ j ∈ smallBlocks b i, (i.val+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : (blockMembers b j).card = i.val+1 := (mem_filter.mp hj).2
      rw [← hj']
      congr 1
      ext x
      simp only [smallClass,blockMembers,mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact And.right
      · intro hx
        exact ⟨by simpa [hx,blockMembers] using hj',hx⟩
    _ = _ := by simp [mul_comm]

theorem exact_small_mass (b : Fin n → B) (i : Fin K) :
    (((i.val+1:ℕ):ℝ) * virtualState b K i) = (smallClass b i).card/n := by
  rw [smallClass_exact_card,virtualState,Nat.cast_mul,mul_div_assoc]

omit [Fintype B] in theorem smallClass_disjoint (b : Fin n → B) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (smallClass b i) (smallClass b j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact hij (Fin.ext (by linarith only [(mem_filter.mp hi).2,(mem_filter.mp hj).2]))

omit [Fintype B] in theorem giant_small_disjoint (b : Fin n → B) (i : Fin K) :
    Disjoint (giantClass b K) (smallClass b i) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have h := (mem_filter.mp hj).2
  have hg := (mem_filter.mp hi).2
  rw [h] at hg
  omega

omit [Fintype B] in theorem virtual_classes_card (b : Fin n → B) :
    (giantClass b K).card + ∑ i : Fin K, (smallClass b i).card = n := by
  let U := (univ : Finset (Fin K)).biUnion (smallClass b)
  have hd : (univ : Finset (Fin K)).toSet.PairwiseDisjoint (smallClass b) := by
    intro i _ j _ hij
    exact smallClass_disjoint b hij
  have hU : U.card = ∑ i : Fin K, (smallClass b i).card := Finset.card_biUnion hd
  have hg : Disjoint (giantClass b K) U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (giant_small_disjoint b i) hx hi
  have hu : giantClass b K ∪ U = Finset.univ := by
    ext x
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    by_cases hx : K < (blockMembers b (b x)).card
    · exact Or.inl (mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    · have hp : 0 < (blockMembers b (b x)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
      let i : Fin K := ⟨(blockMembers b (b x)).card-1,by omega⟩
      exact Or.inr (Finset.mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
        ⟨Finset.mem_univ _,by dsimp [i]; omega⟩⟩)
  rw [←hU,←Finset.card_union_of_disjoint hg,hu,card_univ,Fintype.card_fin]

theorem exact_giant_mass (b : Fin n → B) (hn : 0 < n) :
    giantMass K (virtualState b K) = (giantClass b K).card/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : ((giantClass b K).card : ℝ) + ∑ i : Fin K, ((smallClass b i).card : ℝ) = n := by
    exact_mod_cast virtual_classes_card (K:=K) b
  unfold giantMass smallMass
  simp_rw [exact_small_mass]
  rw [← Finset.sum_div]
  calc
    _ = ((n:ℝ)-∑ i : Fin K,((smallClass b i).card : ℝ))/n := by field_simp
    _ = _ := by rw [show (n:ℝ)-∑ i : Fin K,((smallClass b i).card : ℝ) = (giantClass b K).card by linarith only [hc]]

omit [Fintype B] in theorem virtual_smallClass_fibers (b : Fin n → B) (i : Fin K) :
    ∀ x ∈ smallClass b i,(blockFiber b x).card ≤ K := by
  intro x hx
  have he : blockFiber b x = blockMembers b (b x) := by
    ext y
    simp [blockFiber,blockMembers,eq_comm]
  rw [he,(mem_filter.mp hx).2]
  exact i.isLt

def normalizedUnseen (n : ℕ) (t : ℝ) (edges : Finset (CompleteEdge n))
    (u : OfferSample (CompleteEdge n)) : ℝ :=
  unseenCount t edges u / ((1-t)*(n:ℝ)^2)

theorem normalized_rate_error (n : ℕ) (hn : 0 < n) {t h Δ W r : ℝ} (hth : t ≤ h) (hh : h < 1)
    (he : |W - (1-t)*(n:ℝ)^2*r| ≤ Δ) :
    |W/((1-t)*(n:ℝ)^2)-r| ≤ Δ/((1-h)*(n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (1-h)*(n:ℝ)^2 := mul_pos (sub_pos.mpr hh) (sq_pos_of_pos hn')
  have hle : (1-h)*(n:ℝ)^2 ≤ (1-t)*(n:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hth _) (sq_nonneg _)
  have hP : 0 < (1-t)*(n:ℝ)^2 := hp.trans_le hle
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans he
  rw [div_sub',abs_div,abs_of_nonneg hP.le]
  · exact (div_le_div_of_nonneg_right he hP.le).trans (div_le_div_of_nonneg_left hΔ hp hle)
  · exact hP.ne'

theorem virtual_normalized_eligible_rates (b : Fin n → B) (hn : 0 < n)
    (u : OfferSample (CompleteEdge n)) {t h Δ : ℝ} (ht : t ∈ Set.Icc 0 h) (hh : h < 1)
    (hu : ∀ U V : Finset (Fin n), |unseenCount t (cutEdges U V) u -
      (1-t)*(cutEdges U V).card| ≤ Δ) :
    (∀ i j : Fin K, i < j →
      |normalizedUnseen n t (cutEdges (smallClass b i) (smallClass b j)) u -
        pairRate (virtualState b K) i j| ≤ Δ/((1-h)*(n:ℝ)^2)) ∧
    (∀ i : Fin K,
      |normalizedUnseen n t (cutEdges (giantClass b K) (smallClass b i)) u -
        giantRate (virtualState b K) i| ≤ Δ/((1-h)*(n:ℝ)^2)) ∧
    (∀ i : Fin K,
      |normalizedUnseen n t (eligibleWithin b (smallClass b i)) u -
        pairRate (virtualState b K) i i| ≤ (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have hc := hu (smallClass b i) (smallClass b j)
    rw [cutEdges_cross_card (smallClass_disjoint b hij.ne),Nat.cast_mul] at hc
    apply normalized_rate_error n hn ht.2 hh
    have hr : (1-t)*(n:ℝ)^2*pairRate (virtualState b K) i j =
        (1-t)*((smallClass b i).card*(smallClass b j).card : ℝ) := by
      rw [pairRate,if_neg hij.ne,if_pos hij,exact_small_mass]
      simp only [mul_assoc,exact_small_mass]
      field_simp
    rwa [hr]
  · intro i
    have hc := hu (giantClass b K) (smallClass b i)
    rw [cutEdges_cross_card (giant_small_disjoint b i),Nat.cast_mul] at hc
    apply normalized_rate_error n hn ht.2 hh
    have hr : (1-t)*(n:ℝ)^2*giantRate (virtualState b K) i =
        (1-t)*((giantClass b K).card*(smallClass b i).card : ℝ) := by
      rw [giantRate,exact_giant_mass b hn]
      simp only [mul_assoc,exact_small_mass]
      field_simp
    rwa [hr]
  · intro i
    have hc := actual_diagonal_prescaled_rate_error b (smallClass b i) (virtual_smallClass_fibers b i)
      u ⟨ht.1,ht.2.trans hh.le⟩ (hu _ _)
    apply normalized_rate_error n hn ht.2 hh
    have hr : (1-t)*(n:ℝ)^2*pairRate (virtualState b K) i i =
        (1-t)*((smallClass b i).card^2/2 : ℝ) := by
      rw [pairRate,if_pos rfl,exact_small_mass]
      field_simp
    rw [hr]
    refine hc.trans (add_le_add_left ?_ Δ)
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (card_le_univ (smallClass b i)).trans_eq (Fintype.card_fin n)) (by positivity)

#print axioms virtual_normalized_eligible_rates
#print axioms smallClass_exact_card
#print axioms exact_giant_mass
end AABFluid
