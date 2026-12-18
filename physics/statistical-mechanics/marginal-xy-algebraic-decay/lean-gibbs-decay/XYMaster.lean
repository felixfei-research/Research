import XYActualFar
open Set Finset
noncomputable section
namespace MarginalXY

def Envelope {n : ℕ} (G : Geometry n) (B : ℝ) (K : Fin n → Fin n → ℝ) :=
  ∀ p ∈ bonds n, 0 ≤ K p.1 p.2 ∧ K p.1 p.2 ≤ B/(1+G.d p.1 p.2)^4

def envelopeValues (B : ℝ) (m : ℕ) : Set ℝ :=
  insert 0 {v | ∃ (n : ℕ) (G : Geometry (n+1)) (K : Fin (n+1) → Fin (n+1) → ℝ)
    (x y : Fin (n+1)), Envelope G B K ∧ (2:ℝ)^m ≤ radial G x y ∧ v = cosCorrelation K x y}

def envelopeCorr (B : ℝ) (m : ℕ) : ℝ := sSup (envelopeValues B m)

lemma envelope_bdd (B : ℝ) (m : ℕ) : BddAbove (envelopeValues B m) := by
  refine ⟨1,?_⟩
  rintro z (hz|hz)
  · rw [hz]; norm_num
  · obtain ⟨n,G,K,x,y,_,_,rfl⟩ := hz
    exact cosCorrelation_le_one K x y

lemma envelope_nonneg (B : ℝ) (m : ℕ) : 0 ≤ envelopeCorr B m :=
  le_csSup (envelope_bdd _ _) (Set.mem_insert _ _)

-- The explicit upper bound 1, independent of how bddAbove's witness was chosen.
lemma envelope_le_one' (B : ℝ) (m : ℕ) : envelopeCorr B m ≤ 1 := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro z (hz|hz)
  · rw [hz]; norm_num
  · obtain ⟨n,G,K,x,y,_,_,rfl⟩ := hz
    exact cosCorrelation_le_one K x y

lemma member_le_envelope {n : ℕ} (G : Geometry (n+1)) (B : ℝ)
    (K : Fin (n+1) → Fin (n+1) → ℝ) (x y : Fin (n+1)) (m : ℕ)
    (hK : Envelope G B K) (hm : (2:ℝ)^m ≤ radial G x y) :
    cosCorrelation K x y ≤ envelopeCorr B m :=
  le_csSup (envelope_bdd _ _) (Set.mem_insert_of_mem _ ⟨n,G,K,x,y,hK,hm,rfl⟩)

lemma small_boost_envelope {n : ℕ} (G : Geometry n) (B : ℝ) (hB : 0 ≤ B)
    (K : Fin n → Fin n → ℝ) (hK : Envelope G B K)
    (a : Fin n → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Envelope G (Real.cosh 1*B) (lineCoupling K (smallBoost K a) t) := by
  intro p hp
  obtain ⟨hk,hk'⟩ := hK p hp
  unfold lineCoupling smallBoost
  by_cases hh : |a p.1-a p.2| ≤ 1
  · rw [if_pos hh]
    have hcos := Real.one_le_cosh (a p.1-a p.2)
    have hcos' : Real.cosh (a p.1-a p.2) ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.2 (by simpa using hh)
    unfold boosted
    have hm : 0 ≤ K p.1 p.2*Real.cosh (a p.1-a p.2)-K p.1 p.2 := by nlinarith
    refine ⟨add_nonneg hk (mul_nonneg ht.1.le hm),?_⟩
    calc
      _ ≤ K p.1 p.2 * Real.cosh (a p.1-a p.2) := by
        nlinarith [mul_le_of_le_one_left hm ht.2.le]
      _ ≤ (B/(1+G.d p.1 p.2)^4)*Real.cosh 1 :=
        mul_le_mul hk' hcos' (Real.cosh_pos _).le (by
          have := G.nonneg p.1 p.2
          positivity)
      _ = _ := by ring
  · rw [if_neg hh,mul_zero,add_zero]
    refine ⟨hk,hk'.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by
      have := G.nonneg p.1 p.2
      positivity)
    have h := Real.one_le_cosh 1
    nlinarith

-- Native shell cost coefficient from the two exact aggregate estimates.
def masterCoeff (B : ℝ) := B*(2500*Real.exp 1+10000*(384/7))

lemma profileCost_ge_one (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) (j : ℕ) :
    1 ≤ profileCost F j := by
  unfold profileCost
  linarith [Finset.sum_nonneg (s:=Finset.range (j+3)) (fun i _ => hF i)]


theorem actual_master_single {n : ℕ} (G : Geometry (n+1)) (B : ℝ) (hB : 0 ≤ B)
    (K : Fin (n+1) → Fin (n+1) → ℝ) (hK : Envelope G B K) (x y : Fin (n+1))
    (m : ℕ) (hm : (2:ℝ)^m ≤ radial G x y) (ε : ℝ) (he : 0 ≤ ε)
    (he1 : ε ≤ 1/2) (he2 : ε ≤ Real.log (3/2)) (g : ℕ → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) (hgcut : ∀ i, m ≤ i → g i = 0) :
    cosCorrelation K x y ≤ rotationMajor (masterCoeff B) ε (envelopeCorr (Real.cosh 1*B)) g m := by
  classical
  let a := fun u => radialShift ε m g (radial G x u)
  let F := envelopeCorr (Real.cosh 1*B)
  let W := fun u v => F (distRing G (u,v))
  have hW0 (p : Fin (n+1) × Fin (n+1)) (hp : p ∈ bonds (n+1)) :
      0 ≤ W p.1 p.2 ∧ W p.1 p.2 ≤ F (distRing G p) :=
    ⟨envelope_nonneg _ _, le_rfl⟩
  have hW (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (p : Fin (n+1) × Fin (n+1))
      (hp : p ∈ bonds (n+1)) (_ : |a p.1-a p.2| ≤ 1) :
      cosCorrelation (lineCoupling K (smallBoost K a) t) p.1 p.2 ≤ W p.1 p.2 := by
    apply member_le_envelope G _ _ _ _ _
      (small_boost_envelope G B hB K hK a t ht)
    have hd := (dyadic_contains (G.ge_one _ _ (ne_of_lt (Finset.mem_filter.mp hp).2))).1
    exact hd.trans (by unfold radial; linarith)
  have hexp := actual_rotation_cost K W a x y (fun p hp => (hK p hp).1) hW
  have hn := near_cost_actual G x m ε B he he1 hB g F hg0 hg1 hgcut
    (envelope_nonneg _) K W hK hW0
  have hf := far_cost_actual G x m ε B he he2 hB g hg0 hg1 K hK
  have ha : a x-a y = ε*∑ i ∈ range m, g i := by
    dsimp [a]
    rw [show radial G x x=1 by simp [radial,G.self]]
    exact radial_shift_gain ε m g _ hm
  let w := fun p : Fin (n+1) × Fin (n+1) =>
    K p.1 p.2*(Real.cosh (a p.1-a p.2)-1)
  let f := fun p : Fin (n+1) × Fin (n+1) =>
    smallBoost K a p.1 p.2*W p.1 p.2+largeBoost K a p.1 p.2
  have hnear (p) (hp : p ∈ nearBonds G x) : f p = w p*W p.1 p.2 := by
    have hN : |a p.1-a p.2| ≤ 1 := by
      let u := (oriented G x p).1
      let v := (oriented G x p).2
      let j := shellL G x p
      let k := shellR G x p
      have ho : |a u-a v| = |a p.1-a p.2| := by
        unfold u v oriented
        split
        · rfl
        · exact abs_sub_comm _ _
      rw [← ho]
      have hr := dyadic_contains (radial_ge_one G x u)
      have hs := dyadic_contains (radial_ge_one G x v)
      exact (comparable_pair_cosh_bound ε he he1 m j k g hg0 hg1 _ _ _
        (radial_diff_dist G x u v) hr.1 hr.2.le hs.1 hs.2.le
        (dyadic_mono (oriented_radial_le G x p)) (Finset.mem_filter.mp hp).2).1
    unfold f w smallBoost largeBoost
    rw [if_pos hN,if_pos hN,add_zero]
    unfold boosted
    ring
  have hfar (p) (hp : p ∈ farBonds G x) : f p ≤ w p := by
    have hk := (hK p (Finset.mem_filter.mp hp).1).1
    have hw : 0 ≤ w p := mul_nonneg hk (sub_nonneg.mpr (Real.one_le_cosh _))
    have heq : boosted K a p.1 p.2-K p.1 p.2 = w p := by unfold boosted w; ring
    unfold f smallBoost largeBoost
    split
    · rw [add_zero,heq]
      exact mul_le_of_le_one_right hw (envelope_le_one' _ _)
    · rw [zero_mul,zero_add,heq]
  have hsum : (∑ p ∈ bonds (n+1), f p) =
      (∑ p ∈ nearBonds G x, f p) + ∑ p ∈ farBonds G x, f p := by
    have hcompl : farBonds G x = (bonds (n+1)).filter
        (fun p => ¬shellR G x p ≤ shellL G x p+1) := by
      unfold farBonds
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp,h⟩; exact ⟨hp,by omega⟩
      · rintro ⟨hp,h⟩; exact ⟨hp,by omega⟩
    rw [hcompl]
    exact (Finset.sum_filter_add_sum_filter_not (s:=bonds (n+1))
      (p:= fun p => shellR G x p ≤ shellL G x p+1) (f:=f)).symm
  have hs₁ : (∑ p ∈ nearBonds G x, f p) ≤
      2500 * Real.exp 1 * ε^2 * B * ∑ i ∈ range m, g i^2 * profileCost F i := by
    rw [Finset.sum_congr rfl hnear]
    exact hn
  have hs₂ : (∑ p ∈ farBonds G x, f p) ≤
      10000 * B * ε^2 * (384/7:ℝ) * ∑ i ∈ range m, g i^2 := (Finset.sum_le_sum hfar).trans hf
  have hfS : (∑ i ∈ range m, g i^2) ≤ ∑ i ∈ range m, g i^2*profileCost F i := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (profileCost_ge_one F (envelope_nonneg _) i) (sq_nonneg (g i))
  have ht := add_le_add hs₁ (hs₂.trans (mul_le_mul_of_nonneg_left hfS (by positivity)))
  have heq : (∑ p ∈ bonds (n+1), smallBoost K a p.1 p.2 * W p.1 p.2) +
      (∑ p ∈ bonds (n+1), largeBoost K a p.1 p.2) = ∑ p ∈ bonds (n+1), f p := by
    rw [← Finset.sum_add_distrib]
  apply hexp.trans
  unfold rotationMajor
  apply Real.exp_le_exp.mpr
  rw [ha,neg_mul,add_assoc,heq,hsum]
  apply add_le_add_left _ _
  convert ht using 1 <;> unfold masterCoeff <;> ring

#print axioms actual_master_single
end MarginalXY
