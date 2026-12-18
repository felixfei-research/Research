import FA1FGeneralMarkedTest
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront
attribute [local irreducible] finiteInteriorTime actualInteriorTime boundaryObs
set_option maxHeartbeats 600000 in
theorem attemptCoefficient_moving_test_tendsto {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C)
    (f : MarkedFamily) (W : ℕ→MarkedFamily)
    (hW : ∀ n z, ‖W n z‖≤C) (hT : ∀ z, Tendsto (fun N=>W N z) atTop (𝓝 (f z)))
    (k : ℕ) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    Tendsto (fun N => attemptCoefficient (finiteInteriorTime N q) q (W N) k t z) atTop
      (𝓝 (attemptCoefficient (actualInteriorTime hq hQ) q f k t z)) := by
  induction k generalizing t z with
  | zero => exact finiteInterior_apply_tendsto hq hQ ht (hT z)
  | succ k ih =>
    let F (N : ℕ) (s : ℝ) := finiteInteriorTime N q s
      (boundaryObs q (attemptCoefficient (finiteInteriorTime N q) q (W N) k (t-s)) z)
    let G (s : ℝ) := actualInteriorTime hq hQ s
      (boundaryObs q (attemptCoefficient (actualInteriorTime hq hQ) q f k (t-s)) z)
    let B (s : ℝ) := C*(t-s)^k/(k.factorial:ℝ)
    change Tendsto (fun N=>∫ s in 0..t,F N s) atTop (𝓝 (∫ s in 0..t,G s))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (l:=(atTop : Filter ℕ))
      (F:=F) (f:=G) (μ:=volume) (a:=0) (b:=t) B ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro N
      have HB : Continuous (fun s : ℝ=>boundaryObs q
          (attemptCoefficient (finiteInteriorTime N q) q (W N) k (t-s)) z) :=
        boundaryObs_continuous_family q (fun s : ℝ=>attemptCoefficient (finiteInteriorTime N q) q (W N) k (t-s))
          (fun j => (attemptCoefficient_continuous (finiteInteriorTime N q)
            (finiteInterior_joint_continuous N hq hQ) q (W N) k j).comp
              ((continuous_const : Continuous (fun _ : ℝ=>t)).sub continuous_id)) z
      have HC : Continuous (F N) := by
        change Continuous (fun s : ℝ => finiteInteriorTime N q s
          (boundaryObs q (attemptCoefficient (finiteInteriorTime N q) q (W N) k (t-s)) z))
        have E : Continuous (fun p : ℝ × FrontObs => finiteInteriorTime N q p.1 p.2) :=
          finiteInterior_joint_continuous N hq hQ
        simpa only [Function.comp_def] using E.comp ((continuous_id : Continuous (fun s : ℝ=>s)).prodMk HB)
      exact HC.aestronglyMeasurable
    · apply Eventually.of_forall
      intro N
      apply Eventually.of_forall
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      have hB : 0≤B s := div_nonneg (mul_nonneg hC (pow_nonneg (sub_nonneg.mpr hs.2) _)) (by positivity)
      apply (finiteInteriorTime_norm_le N hq hQ s hs.1.le _).trans
      exact boundaryObs_norm_le hq hQ hB _ (fun j=>attemptCoefficient_bound (P:=finiteInteriorTime N q)
        (finiteInterior_joint_continuous N hq hQ) (finiteInteriorTime_norm_le N hq hQ)
        hq hQ hC (W N) (hW N) k (t-s) (sub_nonneg.mpr hs.2) j) z
    · have HT : Continuous (fun s : ℝ=>t-s) := continuous_const.sub continuous_id
      have H : Continuous B :=
        ((continuous_const (y:=C)).mul (HT.pow k)).div_const (k.factorial:ℝ)
      exact H.intervalIntegrable (μ:=(volume : Measure ℝ)) 0 t
    · apply Eventually.of_forall
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact finiteInterior_apply_tendsto hq hQ hs.1.le (boundaryObs_tendsto
        (fun j=>ih (t-s) (sub_nonneg.mpr hs.2) j) z)



theorem attempt_law_moving_tests_tendsto {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C)
    (f : MarkedFamily) (W : ℕ→MarkedFamily)
    (hW : ∀ n z, ‖W n z‖≤C) (hT : ∀ z, Tendsto (fun N=>W N z) atTop (𝓝 (f z)))
    (t : ℝ) (ht : 0≤t) (z : ℤ) :
    Tendsto (fun N=>applyAttemptLaw (finiteInteriorTime N q) q (W N) t z) atTop
      (𝓝 (applyAttemptLaw (actualInteriorTime hq hQ) q f t z)) := by
  unfold applyAttemptLaw
  apply tendsto_const_nhds.smul
  exact tendsto_tsum_of_dominated_convergence (attempt_count_weights_summable t C)
    (fun k=>attemptCoefficient_moving_test_tendsto hq hQ hC f W hW hT k t ht z)
    (Eventually.of_forall fun N k=>attemptCoefficient_bound
      (finiteInterior_joint_continuous N hq hQ) (finiteInteriorTime_norm_le N hq hQ)
      hq hQ hC (W N) (hW N) k t ht z)

lemma attemptLaw_norm_le {P : InteriorFlow}
    (hP : Continuous (Function.uncurry P)) (hNorm : ∀ t≥0, ∀ f, ‖P t f‖≤‖f‖)
    {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (F : MarkedFamily)
    (hF : ∀ z, ‖F z‖≤C) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    ‖applyAttemptLaw P q F t z‖≤C := by
  let b (k : ℕ) := C*t^k/(k.factorial:ℝ)
  have hS : Summable b := attempt_count_weights_summable t C
  have hB (k : ℕ) : ‖attemptCoefficient P q F k t z‖≤b k :=
    attemptCoefficient_bound hP hNorm hq hQ hC F hF k t ht z
  have H := (norm_tsum_le_tsum_norm (hS.of_nonneg_of_le (fun _=>norm_nonneg _) hB)).trans
    (Summable.tsum_le_tsum hB (hS.of_nonneg_of_le (fun _=>norm_nonneg _) hB) hS)
  unfold applyAttemptLaw
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans_eq
  simp only [b,mul_div_assoc]
  rw [tsum_mul_left,←congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) t,← Real.exp_eq_exp_ℝ,
    mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

lemma expMarked_add_generic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : End E) (s t : ℝ) :
    NormedSpace.exp ℝ ((s+t) • A)=NormedSpace.exp ℝ (s • A)*NormedSpace.exp ℝ (t • A) := by
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)]

set_option maxHeartbeats 600000 in
lemma finite_attemptLaw_semigroup {q : ℝ} (hq : 0≤q) (hQ : q≤1) (N : ℕ) (s t : ℝ)
    (hs : 0≤s) (ht : 0≤t) (F : MarkedFamily) {C : ℝ} (hC : 0≤C) (hF : ∀ z, ‖F z‖≤C) (z : ℤ) :
    applyAttemptLaw (finiteInteriorTime N q) q (applyAttemptLaw (finiteInteriorTime N q) q F t) s z =
      applyAttemptLaw (finiteInteriorTime N q) q F (s+t) z := by
  ext x
  let T := applyAttemptLaw (finiteInteriorTime N q) q F t
  let g := sampleMarkedFamily N F hC hF
  have HT : ∀ z, ‖T z‖≤C := attemptLaw_norm_le (finiteInterior_joint_continuous N hq hQ)
    (finiteInteriorTime_norm_le N hq hQ) hq hQ hC F hF t ht
  change applyAttemptLaw (finiteInteriorTime N q) q T s z x=_
  rw [finite_exact_attempt_general_test hq hQ N s hs T hC HT,
    finite_exact_attempt_general_test hq hQ N (s+t) (add_nonneg hs ht) F hC hF]
  have HE : sampleMarkedFamily N T hC HT = NormedSpace.exp ℝ (t • fullMarkedGen N q) g := by
    ext y
    rcases y with ⟨u,j⟩
    rw [sampleMarkedFamily_apply]
    change applyAttemptLaw (finiteInteriorTime N q) q F t j (extendState N u) = _
    rw [finite_exact_attempt_general_test hq hQ N t ht F hC hF,restrict_extend]
  rw [HE]
  have HA := expMarked_add_generic (E:=FiniteMarkedObs N) (fullMarkedGen N q) s t
  change _ = NormedSpace.exp ℝ ((s+t) • fullMarkedGen N q) g (restrictState N x,z)
  rw [HA,ContinuousLinearMap.mul_apply]

theorem actual_attemptLaw_semigroup {q : ℝ} (hq : 0≤q) (hQ : q≤1) (s t : ℝ)
    (hs : 0≤s) (ht : 0≤t) (F : MarkedFamily) {C : ℝ} (hC : 0≤C) (hF : ∀ z, ‖F z‖≤C) (z : ℤ) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (applyAttemptLaw (actualInteriorTime hq hQ) q F t) s z =
      applyAttemptLaw (actualInteriorTime hq hQ) q F (s+t) z := by
  let W N := applyAttemptLaw (finiteInteriorTime N q) q F t
  have HW (N : ℕ) : ∀ j, ‖W N j‖≤C := attemptLaw_norm_le (finiteInterior_joint_continuous N hq hQ)
    (finiteInteriorTime_norm_le N hq hQ) hq hQ hC F hF t ht
  have HT (j : ℤ) : Tendsto (fun N=>W N j) atTop
      (𝓝 (applyAttemptLaw (actualInteriorTime hq hQ) q F t j)) :=
    attempt_law_finite_tendsto hq hQ hC F hF t ht j
  apply tendsto_nhds_unique
    (attempt_law_moving_tests_tendsto hq hQ hC _ W HW HT s hs z)
  exact (attempt_law_finite_tendsto hq hQ hC F hF (s+t) (add_nonneg hs ht) z).congr
    (fun N=>(finite_attemptLaw_semigroup hq hQ N s t hs ht F hC hF z).symm)

#print axioms actual_attemptLaw_semigroup
end FA1FFront
