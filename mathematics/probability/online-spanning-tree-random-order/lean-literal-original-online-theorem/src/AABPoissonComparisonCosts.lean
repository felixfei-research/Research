import AABPoissonPhysicalBridge
import AABPoissonCompletionPhysical
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem poisson_physical_upper_expected_completion {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    {ε : ℝ} (hε : 0<ε) (D : PoissonVirtualRule n) (S : Finset (CheapPhysicalOffer n)) :
    let G := (actualPoissonPhysicalReplay K D S).2
    (∫ c,c ∂poissonPhysicalCompletionCostLaw (components G-1) G ε) ≤
      (4/ε)*((virtualComponentCount (actualPoissonVirtualReplay K D S):ℝ)-1)/n + (4/ε)/K := by
  dsimp only
  let G := (actualPoissonPhysicalReplay K D S).2
  have hc : 0<components G := by
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    letI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0,hn⟩⟩
    unfold components
    exact Nat.card_pos (α := G.ConnectedComponent)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hKR : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hStep : components G=components G-1+1 := by omega
  have hMean := (poissonPhysicalCompletionCostLaw_mean hn hε hStep).2.2
  have hres := actualPoissonPhysicalReplay_residual K hK D S
  have hcast : ((components G-1:ℕ):ℝ) = (components G:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤components G),Nat.cast_one]
  change (components G:ℝ)-1 ≤ _ at hres
  rw [← hcast] at hres
  have hK' : (n:ℝ)/(K+1:ℕ) ≤ (n:ℝ)/K := by
    apply div_le_div_of_nonneg_left hnR.le hKR
    exact_mod_cast (show K≤K+1 by omega)
  have hb := hres.trans (add_le_add_left hK' _)
  refine hMean.trans ?_
  calc
    4*(↑(components G-1):ℝ)/(n*ε) =
        (4/(n*ε))*↑(components G-1) := by ring
    _ ≤ (4/(n*ε))*(((virtualComponentCount (actualPoissonVirtualReplay K D S):ℝ)-1)+n/K) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

def poissonSelectedPrice {n : ℕ} (L : List (CheapPhysicalOffer n)) : ℝ :=
  (L.map fun z => z.2.2).sum

theorem poisson_physical_lower_deletion_objective {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    {A M : ℝ} (hA : 0≤A) (hM : 0<M) (L : List (CheapPhysicalOffer n))
    (hpos : ∀ z∈L,0≤z.2.2)
    (hTree : (selectedGraph n (L.map (fun z => z.2.1))).Connected) :
    let keep (z : CheapPhysicalOffer n) := decide (z.2.2≤M/n)
    let b := ((L.filter keep).map (fun z => z.2.1)).foldl (followSelectedVirtual K) (initialPartition n)
    poissonSelectedPrice (L.filter keep) + A*((virtualComponentCount b:ℝ)-1)/n ≤
      (1+A/M)*poissonSelectedPrice L := by
  dsimp only
  let keep (z : CheapPhysicalOffer n) := decide (z.2.2≤M/n)
  let lost := L.filter fun z => !(keep z)
  let b := ((L.filter keep).map (fun z => z.2.1)).foldl (followSelectedVirtual K) (initialPartition n)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : (virtualComponentCount b:ℝ) ≤ lost.length + 1 := by
    exact_mod_cast physicalPoisson_marked_deletion_bound K hK L keep hTree
  have hsum : poissonSelectedPrice (L.filter keep)+poissonSelectedPrice lost = poissonSelectedPrice L := by
    suffices H : ∀ T : List (CheapPhysicalOffer n),
        poissonSelectedPrice (T.filter keep)+poissonSelectedPrice (T.filter fun z => !(keep z)) =
          poissonSelectedPrice T from H L
    intro T
    induction T with
    | nil => simp [poissonSelectedPrice]
    | cons z T ih =>
      cases h : keep z <;> simp [poissonSelectedPrice,h] at ih ⊢ <;> linarith
  have hm : (M/n)*(lost.length:ℝ) ≤ poissonSelectedPrice lost := by
    have H : ∀ z ∈ lost, M/n ≤ z.2.2 := by
      intro z hz
      have hx := (List.mem_filter.mp hz).2
      exact le_of_lt (lt_of_not_ge (by simpa [keep] using hx))
    suffices HL : ∀ T : List (CheapPhysicalOffer n), (∀ z ∈ T, M/n ≤ z.2.2) →
        (M/n)*(T.length:ℝ) ≤ poissonSelectedPrice T from HL lost H
    intro T
    induction T with
    | nil => simp [poissonSelectedPrice]
    | cons z l ih =>
      intro hT
      have hz := hT z (by simp)
      have hl := ih (fun w hw => hT w (List.mem_cons_of_mem _ hw))
      simp only [poissonSelectedPrice,List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons] at hl ⊢
      linarith only [hz,hl]
  have hq : 0≤poissonSelectedPrice (L.filter keep) := by
    unfold poissonSelectedPrice
    exact List.sum_nonneg (fun p hp => by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      exact hpos z (List.mem_filter.mp hz).1)
  have hexp : poissonSelectedPrice lost ≤ poissonSelectedPrice L := by linarith
  have hpen : A*((virtualComponentCount b:ℝ)-1)/n ≤ (A/M)*poissonSelectedPrice L := by
    calc
      _ ≤ A*(lost.length:ℝ)/n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hA) hnR.le
      _ = (A/M)*((M/n)*(lost.length:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm.trans hexp) (by positivity)
  have hcheap : poissonSelectedPrice (L.filter keep) ≤ poissonSelectedPrice L := by
    have hnon : 0≤poissonSelectedPrice lost := (by positivity : 0≤(M/n)*(lost.length:ℝ)) |>.trans hm
    linarith
  linarith only [hpen,hcheap]
#print axioms poisson_physical_upper_expected_completion
#print axioms poisson_physical_lower_deletion_objective
end AABFluid
