import FBMFastMomentProduct

/-!
Exact endpoint regression coordinates from the actual two-slow, infinite
fast fBM state. Each old fast coordinate is orthogonalized against its
new fast coordinate, retaining the actual cross covariance with the new
slow state. Orthogonality and square summability are derived rather than
assuming an endpoint regression kernel.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def fastBackwardResidual (H : PositiveHurst) (s : ℝ) (k : Channel) : WhiteChannels :=
  aggregateFast H k.1 k.2 0 - fastEndpointR H s k.2 • aggregateFast H k.1 k.2 s

def fastBackwardUnit (H : PositiveHurst) (s : ℝ) (k : Channel) : WhiteChannels :=
  (Real.sqrt (1-(fastEndpointR H s k.2)^2))⁻¹ • fastBackwardResidual H s k

def slowRegressionCoeff (H : PositiveHurst) (s : ℝ) (i : Bool) (n : ℕ) : ℝ :=
  shiftedMix H i n s / Real.sqrt (1-(fastEndpointR H s n)^2)

private theorem fastBackwardVar_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < 1-(fastEndpointR H s n)^2 := by
  have hr := fastEndpointR_pos H s n
  have hr' := fastEndpointR_lt_one H hs n
  have hsq := (sq_lt_sq₀ hr.le zero_le_one).2 hr'
  simpa only [one_pow, sub_pos] using hsq

private theorem fastEndpointR_le_first (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    fastEndpointR H s n ≤ fastEndpointR H s 0 := by
  have hrate : fastRate H.h 0 ≤ fastRate H.h n := by
    simp only [fastRate,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) hs)

private theorem inner_fastBackwardResidual (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (k l : Channel) :
    ⟪fastBackwardResidual H s k, fastBackwardResidual H s l⟫_ℝ =
      if k = l then 1-(fastEndpointR H s k.2)^2 else 0 := by
  rcases k with ⟨i,n⟩
  rcases l with ⟨j,m⟩
  by_cases h : (i,n) = (j,m)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    let x := aggregateFast H i n 0
    let y := aggregateFast H i n s
    have h₀ : ⟪x,x⟫_ℝ = 1 := by simp [x,aggregateFast_cov]
    have h₁ : ⟪y,y⟫_ℝ = 1 := by simp [y,aggregateFast_cov]
    have h₂ : ⟪x,y⟫_ℝ = fastEndpointR H s n := fastEndpoints_actualPairCov H hs i n
    have h₃ : ⟪y,x⟫_ℝ = fastEndpointR H s n := (real_inner_comm x y).trans h₂
    simp only [fastBackwardResidual,Prod.fst,Prod.snd,if_true]
    change ⟪x-fastEndpointR H s n • y,x-fastEndpointR H s n • y⟫_ℝ = 1-(fastEndpointR H s n)^2
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h₀,h₁,h₂,h₃]
    ring
  · have ho (t u : ℝ) : ⟪aggregateFast H i n t,aggregateFast H j m u⟫_ℝ = 0 := by
      rw [aggregateFast_cov,if_neg h]
    simp [fastBackwardResidual,h,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,ho]

theorem fastBackwardUnit_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Orthonormal ℝ (fastBackwardUnit H s) := by
  rw [orthonormal_iff_ite]
  intro k l
  by_cases h : k = l
  · subst l
    have hp := fastBackwardVar_pos H hs k.2
    have hh := (Real.sqrt_pos.2 hp).ne'
    simp only [fastBackwardUnit,real_inner_smul_left,real_inner_smul_right,
      inner_fastBackwardResidual H hs.le,if_true]
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp [fastBackwardUnit,real_inner_smul_left,real_inner_smul_right,
      inner_fastBackwardResidual H hs.le,h]

theorem fastBackwardUnit_orthogonal_newFast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (k l : Channel) :
    ⟪fastBackwardUnit H s k, aggregateFast H l.1 l.2 s⟫_ℝ = 0 := by
  rcases k with ⟨i,n⟩
  rcases l with ⟨j,m⟩
  by_cases h : (i,n) = (j,m)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hv : ⟪aggregateFast H i n s,aggregateFast H i n s⟫_ℝ = 1 := by
      simp [aggregateFast_cov]
    simp only [fastBackwardUnit,fastBackwardResidual,Prod.fst,Prod.snd,real_inner_smul_left,
      inner_sub_left,fastEndpoints_actualPairCov H hs i n,hv,mul_one,sub_self,mul_zero]
  · have h0 (t : ℝ) : ⟪aggregateFast H i n t,aggregateFast H j m s⟫_ℝ = 0 := by
      rw [aggregateFast_cov,if_neg h]
    simp [fastBackwardUnit,fastBackwardResidual,real_inner_smul_left,inner_sub_left,h0]

theorem fastBackwardUnit_orthogonal_oldSlow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (k : Channel) (i : Bool) :
    ⟪aggregateU H i 0, fastBackwardUnit H s k⟫_ℝ = 0 := by
  simp [fastBackwardUnit,fastBackwardResidual,real_inner_smul_right,inner_sub_right,
    aggregateU_fast_zero_later H i k.1 k.2 hs,aggregateU_fast_zero_later H i k.1 k.2 le_rfl]

theorem fastBackwardUnit_newSlow_cov (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (k : Channel) (j : Bool) :
    ⟪fastBackwardUnit H s k,aggregateU H j s⟫_ℝ =
      if k.1 = j then slowRegressionCoeff H s j k.2 else 0 := by
  rcases k with ⟨i,n⟩
  have h0 : ⟪aggregateFast H i n s,aggregateU H j s⟫_ℝ = 0 :=
    (real_inner_comm (aggregateU H j s) (aggregateFast H i n s)).trans
      (aggregateU_fast_zero_later H j i n le_rfl)
  simp only [fastBackwardUnit,fastBackwardResidual,Prod.fst,Prod.snd,real_inner_smul_left,
    inner_sub_left,h0,mul_zero,sub_zero]
  rw [aggregateFast_U_cov H i j n hs,sub_zero]
  split_ifs with h
  · simp only [slowRegressionCoeff,shiftedMix,shiftedMixBase,fastSlowBase,div_eq_mul_inv]
    ac_rfl
  · exact mul_zero _

theorem slowRegressionCoeff_sq_summable (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) :
    Summable (fun n ↦ (slowRegressionCoeff H s i n)^2) := by
  let δ := 1-(fastEndpointR H s 0)^2
  have hδ : 0 < δ := fastBackwardVar_pos H hs 0
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((summable_shiftedMix_sq H i hs.le).mul_right δ⁻¹)
  have hn := fastBackwardVar_pos H hs n
  have hd : δ ≤ 1-(fastEndpointR H s n)^2 := by
    simpa only [δ,sub_le_sub_iff_left] using
      (sq_le_sq₀ (fastEndpointR_pos H s n).le (fastEndpointR_pos H s 0).le).2
        (fastEndpointR_le_first H hs.le n)
  rw [slowRegressionCoeff,div_pow,Real.sq_sqrt hn.le,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hδ hd

def oldSlowProjectionCoeff (H : PositiveHurst) (s : ℝ) (i : Bool) : ℝ :=
  Real.exp (-slowRate H.h i*s)

private def slowColumn (H : PositiveHurst) (s : ℝ) (i : Bool) : LatentCoeff :=
  endpointCross H s (lp.single 2 (.inl i) (1 : ℝ))

private theorem slowColumn_coord (H : PositiveHurst) (s : ℝ) (i : Bool) (j : LatentCoordinate) :
    slowColumn H s i j = crossEntry H s j (.inl i) := by
  calc
    _ = ⟪lp.single 2 j (1 : ℝ),slowColumn H s i⟫_ℝ := by rw [lp.inner_single_left]; simp
    _ = _ := endpointCross_matrix H s j (.inl i)

private theorem slowColumn_slow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (i j : Bool) :
    slowColumn H s i (.inl j) = if j = i then oldSlowProjectionCoeff H s i else 0 := by
  rw [slowColumn_coord]
  change ⟪aggregateU H j 0,aggregateU H i s⟫_ℝ = _
  rw [aggregateU_cov H j i hs,sub_zero]
  by_cases h : j = i
  · subst j; rfl
  · simp [h]

private theorem slowColumn_fast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (i : Bool) (k : Channel) :
    slowColumn H s i (.inr k) = if k.1 = i then shiftedMix H i k.2 s else 0 := by
  rw [slowColumn_coord]
  rcases k with ⟨j,n⟩
  change ⟪aggregateFast H j n 0,aggregateU H i s⟫_ℝ = _
  rw [aggregateFast_U_cov H j i n hs,sub_zero]
  rfl

private theorem slowColumn_norm_sq (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) :
    ‖slowColumn H s i‖^2 = oldSlowProjectionCoeff H s i ^ 2 + ∑' n, (shiftedMix H i n s)^2 := by
  let z := slowColumn H s i
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hsum : HasSum (fun j ↦ (z j)^2) (‖z‖^2) := by
    simpa only [h2,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
      lp.hasSum_norm (show 0 < (2 : ℝ≥0∞).toReal by norm_num) z
  have hA : HasSum (fun j : Bool ↦ (z (.inl j))^2) (oldSlowProjectionCoeff H s i ^ 2) := by
    have he (j : Bool) :
        (z (.inl j))^2 = if j = i then oldSlowProjectionCoeff H s i ^ 2 else 0 := by
      rw [show z (.inl j) = slowColumn H s i (.inl j) from rfl, slowColumn_slow H hs.le]
      split_ifs <;> simp
    simp_rw [he]
    exact hasSum_ite_eq i _
  let f : Channel → ℝ := fun k ↦ (z (.inr k))^2
  have hrow (j : Bool) : (fun n ↦ f (j,n)) =
      if j = i then (fun n ↦ (shiftedMix H i n s)^2) else (fun _ ↦ 0) := by
    funext n
    by_cases h : j = i <;> simp [f,z,slowColumn_fast H hs.le,h]
  have hB : Summable f := (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2
    ⟨fun j ↦ by rw [hrow]; split_ifs; exacts [summable_shiftedMix_sq H i hs.le,summable_zero],
      summable_of_finite_support (Set.toFinite _)⟩
  have hBsum : HasSum f (∑' n, (shiftedMix H i n s)^2) := by
    convert hB.hasSum using 1
    rw [hB.tsum_prod]
    symm
    change (∑' j : Bool, ∑' n, f (j,n)) = _
    cases i <;> simp [tsum_fintype,Fintype.univ_bool,hrow]
  exact hsum.unique (HasSum.sum (f := fun j ↦ (z j)^2) hA hBsum)

theorem slowRegression_variance_le_crossNorm (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1) (i : Bool) :
    oldSlowProjectionCoeff H s i ^ 2 + (∑' n, (slowRegressionCoeff H s i n)^2) ≤
      ‖endpointCross H s‖^2/(1-‖endpointCross H s‖^2) := by
  let z := slowColumn H s i
  let δ := 1-‖endpointCross H s‖^2
  have hδ : 0 < δ := by
    unfold δ
    have h := (sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)).2 hN
    simpa only [one_pow,sub_pos] using h
  have hδ₁ : δ ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hd (n : ℕ) : δ ≤ 1-(fastEndpointR H s n)^2 := by
    unfold δ
    rw [sub_le_sub_iff_left]
    exact (sq_le_sq₀ (fastEndpointR_pos H s n).le (norm_nonneg _)).2
      (fastEndpointR_le_crossNorm H hs.le n)
  have hsq :
      (∑' n, (slowRegressionCoeff H s i n)^2) ≤ (∑' n, (shiftedMix H i n s)^2)/δ := by
    rw [div_eq_mul_inv, ← tsum_mul_right]
    exact (slowRegressionCoeff_sq_summable H hs i).tsum_le_tsum
      (fun n ↦ by 
        rw [slowRegressionCoeff,div_pow,Real.sq_sqrt (fastBackwardVar_pos H hs n).le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hδ (hd n))
      ((summable_shiftedMix_sq H i hs.le).mul_right _)
  have ha : oldSlowProjectionCoeff H s i ^ 2 ≤ oldSlowProjectionCoeff H s i ^ 2 / δ := by
    apply (le_div_iff₀ hδ).2
    exact mul_le_of_le_one_right (sq_nonneg _) hδ₁
  have hz : ‖z‖ ≤ ‖endpointCross H s‖ := by
    have h1 : ‖(lp.single 2 (.inl i) (1 : ℝ) : LatentCoeff)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      norm_num
    simpa only [z,slowColumn,h1,mul_one] using
      (endpointCross H s).le_opNorm (lp.single 2 (.inl i) (1 : ℝ))
  calc
    _ ≤ oldSlowProjectionCoeff H s i ^ 2/δ + (∑' n, (shiftedMix H i n s)^2)/δ :=
      add_le_add ha hsq
    _ = ‖z‖^2/δ := by rw [← add_div,← slowColumn_norm_sq H hs i]
    _ ≤ _ := div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hz) hδ.le

theorem slowRegression_variance_lt_one_ninth (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool) :
    oldSlowProjectionCoeff H s i ^ 2 + (∑' n, (slowRegressionCoeff H s i n)^2) < 1/9 := by
  have hN' : ‖endpointCross H s‖ < 1 := hN.trans (by norm_num)
  have h := slowRegression_variance_le_crossNorm H hs hN' i
  have hsq := (sq_lt_sq₀ (norm_nonneg (endpointCross H s)) (show 0 ≤ (1:ℝ)/8 by norm_num)).2 hN
  refine h.trans_lt ((div_lt_iff₀ (by nlinarith : 0 < 1-‖endpointCross H s‖^2)).2 ?_)
  nlinarith

#print axioms fastBackwardUnit_orthonormal
#print axioms fastBackwardUnit_newSlow_cov
#print axioms slowRegressionCoeff_sq_summable
#print axioms slowRegression_variance_lt_one_ninth

end PositiveHurstFBM
