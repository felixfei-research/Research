import FermionicRecovery.ActualWeightedPhysicalH1Cost

/-!
# The zero-slack limit of the exact kept and lost reference charges
The reference coefficient of the kept state tends to one. Only the
collision-lost branch survives as ε↓0, with coefficient √N; every other
lost branch has an actual √ε factor. This gives the strict order of
limits for the pure recovery without an uncontrolled two-parameter
sequence or a hypothetical unknown contact estimate.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1100000

variable {d n : ℕ}

theorem equal_root_mask_continuous (t : MinimumMaskKind) : Continuous (equalRootMask t) := by
  cases t
  · exact continuous_const
  · exact Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  · exact Real.continuous_sqrt

theorem literal_real_scaled_state_H1_error
    (C : ℝ) (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    actualPureH1DiffSq (fun X => (C:ℂ)*u X) u (fun p X => (C:ℂ)*q p X) q =
      (C-1)^2*actualPureH1DiffSq u (fun _ => 0) q (fun _ _ => 0) := by
  have hU (X : PhysicalConfig d n) : (C:ℂ)*u X-u X = ((C-1:ℝ):ℂ)*u X := by
    push_cast
    ring
  have hQ (p : PhysicalAxis d n) (X : PhysicalConfig d n) :
      (C:ℂ)*q p X-q p X = ((C-1:ℝ):ℂ)*q p X := by
    push_cast
    ring
  unfold actualPureH1DiffSq
  simp_rw [hU,hQ,Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,integral_const_mul,sub_zero]
  rw [← Finset.mul_sum,mul_add]

theorem exact_reference_mask_coefficients_continuous_zero :
    let C (ε : ℝ) := ∏ _ : Fin (n+1), √(1-ε)
    let L (j : Fin (n+1)) (ε : ℝ) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
    Continuous C ∧ C 0=1 ∧
    (∀ j, Continuous (L j)) ∧
    ∀ j, L j 0 = if j.val=0 then √((n+1:ℕ):ℝ) else 0 := by
  let C (ε : ℝ) := ∏ _ : Fin (n+1), √(1-ε)
  let L (j : Fin (n+1)) (ε : ℝ) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
  have hC : Continuous C :=
    continuous_finset_prod _ fun _ _ => Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hL (j : Fin (n+1)) : Continuous (L j) :=
    continuous_const.mul (continuous_finset_prod _ fun l _ => equal_root_mask_continuous (actualLostBodyKind j l))
  refine ⟨hC,by simp [C],hL,?_⟩
  intro j
  by_cases hJ : j.val=0
  · have hFactor (l : Fin (n+1)) : equalRootMask (actualLostBodyKind j l) 0 = 1 := by
      by_cases hl : l.val=0 <;> simp [actualLostBodyKind,equalRootMask,hJ,hl]
    simp only [L,if_pos hJ,hFactor,Finset.prod_const_one,mul_one]
  · have hFactor : equalRootMask (actualLostBodyKind j j) 0=0 := by
      simp [actualLostBodyKind,equalRootMask,hJ]
    change √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) 0) =
      if j.val=0 then √((n+1:ℕ):ℝ) else 0
    rw [if_neg hJ,Finset.prod_eq_zero (Finset.mem_univ j) hFactor,mul_zero]

theorem actual_lost_reference_cost_limit
    (δ : ℝ) (Q S : PhysicalConfig d n → ℂ) (qQ qS : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    let Cj (j : Fin (n+1)) (ε : ℝ) :=
      √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
    let T (j : Fin (n+1)) (X : PhysicalConfig d n) := if j.val=0 then S X else Q X
    let qT (j : Fin (n+1)) (p : PhysicalAxis d n) (X : PhysicalConfig d n) :=
      if j.val=0 then qS p X else qQ p X
    Tendsto (fun ε : ℝ => ∑ j, actualComplexLocalizationH1 δ
      (fun X => (Cj j ε:ℂ)*T j X) (fun p X => (Cj j ε:ℂ)*qT j p X)) (𝓝 0)
      (𝓝 (((n+1:ℕ):ℝ)*actualComplexLocalizationH1 δ S qS)) := by
  let Cj (j : Fin (n+1)) (ε : ℝ) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
  let T (j : Fin (n+1)) (X : PhysicalConfig d n) := if j.val=0 then S X else Q X
  let qT (j : Fin (n+1)) (p : PhysicalAxis d n) (X : PhysicalConfig d n) :=
    if j.val=0 then qS p X else qQ p X
  have hRef := exact_reference_mask_coefficients_continuous_zero (n := n)
  have hCc (j : Fin (n+1)) : Continuous (Cj j) := hRef.2.2.1 j
  have hC0 (j : Fin (n+1)) : Cj j 0 = if j.val=0 then √((n+1:ℕ):ℝ) else 0 := hRef.2.2.2 j
  have hConv (j : Fin (n+1)) : Tendsto (fun ε : ℝ => actualComplexLocalizationH1 δ
      (fun X => (Cj j ε:ℂ)*T j X) (fun p X => (Cj j ε:ℂ)*qT j p X)) (𝓝 0)
      (𝓝 ((Cj j 0)^2*actualComplexLocalizationH1 δ (T j) (qT j))) := by
    simpa only [actualComplexLocalizationH1_real_scale] using
      ((hCc j).continuousAt.tendsto.pow 2).mul_const (actualComplexLocalizationH1 δ (T j) (qT j))
  have hS := tendsto_finset_sum Finset.univ (fun j _ => hConv j)
  have hE : (∑ j : Fin (n+1), (Cj j 0)^2*actualComplexLocalizationH1 δ (T j) (qT j)) =
      ((n+1:ℕ):ℝ)*actualComplexLocalizationH1 δ S qS := by
    rw [Fin.sum_univ_succ]
    have hCzero : Cj 0 0 = √((n+1:ℕ):ℝ) := by
      exact (hC0 0).trans (if_pos (show (0 : Fin (n+1)).val = 0 from rfl))
    have hTzero : T 0 = S := by
      funext X
      simp [T]
    have hQzero : qT 0 = qS := by
      funext p X
      simp [qT]
    have hRest : (∑ i : Fin n, (Cj i.succ 0)^2*actualComplexLocalizationH1 δ (T i.succ) (qT i.succ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hI : i.succ.val ≠ 0 := by simp
      rw [hC0 i.succ,if_neg hI] <;> simp
    rw [hCzero,hTzero,hQzero,Real.sq_sqrt (Nat.cast_nonneg _),hRest,add_zero]
  simpa only [hE] using hS

end FermionicRecovery
