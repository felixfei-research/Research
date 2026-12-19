import AABUnseenConcentration

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000

variable {E : Type*} [Fintype E]

omit [Fintype E] in theorem unseenCount_antitone (L : Finset E) (u : OfferSample E) :
    Antitone (fun t => unseenCount t L u) := by
  intro a b hab
  unfold unseenCount
  apply Finset.sum_le_sum
  intro e _
  unfold unseenIndicator
  by_cases he : b < (u e).1
  · simp [he,hab.trans_lt he]
  · by_cases ha : a < (u e).1 <;> simp [ha,he]

def unitMesh (N : ℕ) (i : Fin (N+1)) : ℝ := i.val/N

theorem unitMesh_mem (N : ℕ) (hN : 0 < N) (i : Fin (N+1)) :
    unitMesh N i ∈ Set.Icc 0 1 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN'.le,(div_le_one hN').mpr ?_⟩
  exact_mod_cast (Nat.le_of_lt_succ i.isLt)

theorem unitMesh_bracket (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ i j : Fin (N+1), unitMesh N i ≤ t ∧ t ≤ unitMesh N j ∧
      unitMesh N j - unitMesh N i ≤ 1/N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let x : ℝ := t*N
  have hx : 0 ≤ x := mul_nonneg ht.1 hn.le
  have hX : x ≤ (N:ℝ) := mul_le_of_le_one_left hn.le ht.2
  let i := Nat.floor x
  let j := Nat.ceil x
  have hi : i ≤ N := Nat.floor_le_of_le hX
  have hj : j ≤ N := Nat.ceil_le.mpr hX
  have hji : j ≤ i+1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one x).le
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩,?_,?_,?_⟩
  · exact (div_le_iff₀ hn).mpr (Nat.floor_le hx)
  · exact (le_div_iff₀ hn).mpr (Nat.le_ceil x)
  · change (j:ℝ)/N - (i:ℝ)/N ≤ 1/N
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hn.le
    have hji' : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hji
    linarith

theorem actual_unseen_adaptive_mesh {C : Type*} [Fintype C]
    (family : C → Finset E) (N : ℕ) (hN : 0 < N)
    (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hcount : ∀ c, ((family c).card : ℝ) ≤ D) :
    (genuineMarkedArrival E).real
      {u | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ c,
        δ + D/N ≤ |unseenCount t (family c) u - (1-t)*(family c).card|} ≤
      (Fintype.card C : ℝ) * (N+1) * (2*Real.exp (-2*δ^2/D)) := by
  let m := genuineMarkedArrival E
  let event (p : C × Fin (N+1)) : Set (OfferSample E) :=
    {u | δ ≤ |unseenCount (unitMesh N p.2) (family p.1) u -
      (1-unitMesh N p.2)*(family p.1).card|}
  let V : Set (OfferSample E) := {u | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ c,
      δ + D/N ≤ |unseenCount t (family c) u - (1-t)*(family c).card|}
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsub : V ⊆ ⋃ p, event p := by
    intro u hu
    by_contra hbad
    have hgood (p : C × Fin (N+1)) : |unseenCount (unitMesh N p.2) (family p.1) u -
        (1-unitMesh N p.2)*(family p.1).card| < δ :=
      lt_of_not_ge (fun hh => hbad (mem_iUnion.mpr ⟨p,hh⟩))
    obtain ⟨t,ht,c,he⟩ := hu
    obtain ⟨i,j,hi,hj,hij⟩ := unitMesh_bracket N hN ht
    have hnC : 0 ≤ ((family c).card : ℝ) := Nat.cast_nonneg _
    have h1 := abs_lt.mp (hgood (c,i))
    have h2 := abs_lt.mp (hgood (c,j))
    have hUi := unseenCount_antitone (family c) u hi
    have hLj := unseenCount_antitone (family c) u hj
    have hdiv : (1:ℝ)/N * (family c).card ≤ D/N := by
      rw [div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (hcount c) hn.le
    have hdi : (t-unitMesh N i)*(family c).card ≤ D/N :=
      (mul_le_mul_of_nonneg_right (by linarith) hnC).trans hdiv
    have hdj : (unitMesh N j-t)*(family c).card ≤ D/N :=
      (mul_le_mul_of_nonneg_right (by linarith) hnC).trans hdiv
    have ht1 : unseenCount t (family c) u - (1-t)*(family c).card < δ+D/N := by
      linarith only [h1.2,hUi,hdi]
    have ht2 : -(δ+D/N) < unseenCount t (family c) u - (1-t)*(family c).card := by
      linarith only [h2.1,hLj,hdj]
    exact not_lt_of_ge he (abs_lt.mpr ⟨ht2,ht1⟩)
  have hfixed (p : C × Fin (N+1)) : m.real (event p) ≤ 2*Real.exp (-2*δ^2/D) := by
    by_cases hp : (family p.1).card = 0
    · have hL : family p.1 = ∅ := Finset.card_eq_zero.mp hp
      simp [event,hL,unseenCount,not_le_of_gt hδ]
      positivity
    · have hab := unitMesh_mem N hN p.2
      refine (actual_unseen_count_fixed_time _ hab.1 hab.2 (family p.1) δ hδ.le).trans ?_
      have hc : 0 < ((family p.1).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left (inv_anti₀ hc (hcount p.1))
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  calc
    _ ≤ m.real (⋃ p,event p) := measureReal_mono hsub
    _ ≤ ∑ p,m.real (event p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : C × Fin (N+1), 2*Real.exp (-2*δ^2/D) :=
      Finset.sum_le_sum fun p _ => hfixed p
    _ = _ := by simp

#print axioms actual_unseen_adaptive_mesh
end AABFluid
