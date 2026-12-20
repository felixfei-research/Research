import FBMFastLikelihoodPrefix
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
The random likelihood of the actual infinite fast OU endpoint lists.
The true prefixes and their normalized inverses are Cauchy in L²
by exact mixed moment identities. Their limits give a strictly positive
finite L² likelihood on the independent standardized reference.
The final identification on endpoint cylinders is a separate file.
-/

noncomputable section


set_option maxHeartbeats 600000
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PositiveHurstFBM

theorem cauchySeq_of_likelihood_distance_sq {E : Type*} [MetricSpace E]
    (X : ℕ → E) (m : ℕ → ℝ) {a : ℝ} (hm : Tendsto m atTop (𝓝 a))
    (hd : ∀ i j, i ≤ j → dist (X i) (X j)^2 = m j - m i) :
    CauchySeq X := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hm.cauchySeq (ε^2) (pow_pos hε 2)
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have hid (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (hij : i ≤ j) :
      dist (X i) (X j) < ε := by
    have he := hN j hj i hi
    rw [Real.dist_eq] at he
    have hs : dist (X i) (X j)^2 < ε^2 := by
      rw [hd i j hij]
      exact (le_abs_self (m j - m i)).trans_lt he
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp hs
  rcases le_total i j with h | h
  · exact hid i j hi hj h
  · rw [dist_comm]
    exact hid j i hj hi h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem positive_likelihood_limit_of_inverse_Cauchy (X Y : ℕ → Lp ℝ 2 μ) (d : ℕ → ℝ) {D : ℝ}
    (hX : CauchySeq X) (hY : CauchySeq Y) (hD : 0 < D) (hd : Tendsto d atTop (𝓝 D))
    (hpos : ∀ n, ∀ᵐ ω ∂μ, 0 < X n ω)
    (hh : ∀ n, ∀ᵐ ω ∂μ, X n ω * Y n ω = d n) :
    ∃ P Q : Lp ℝ 2 μ,
      Tendsto X atTop (𝓝 P) ∧ Tendsto Y atTop (𝓝 Q) ∧
      (∀ᵐ ω ∂μ, 0 < P ω ∧ P ω * Q ω = D) := by
  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete hX
  obtain ⟨Q,hQ⟩ := cauchySeq_tendsto_of_complete hY
  refine ⟨P,Q,hP,hQ,?_⟩
  obtain ⟨n,hn,hPn⟩ := (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae'
  obtain ⟨m,hm,hQm⟩ := ((tendstoInMeasure_of_tendsto_Lp hQ).comp hn).exists_seq_tendsto_ae'
  filter_upwards [hPn,hQm,ae_all_iff.mpr hh,ae_all_iff.mpr hpos] with ω htP htQ hhω hpω
  have hPP := htP.comp hm
  have hBoth : Tendsto (fun j ↦ X (n (m j)) ω * Y (n (m j)) ω) atTop (𝓝 (P ω * Q ω)) :=
    hPP.mul htQ
  have hDeq : Tendsto (fun j ↦ X (n (m j)) ω * Y (n (m j)) ω) atTop (𝓝 D) :=
    (tendsto_congr' (Eventually.of_forall fun j ↦ hhω (n (m j)))).2 (hd.comp (hn.comp hm))
  have hpq := tendsto_nhds_unique hBoth hDeq
  have hP0 : 0 ≤ P ω := ge_of_tendsto' hPP (fun j ↦ (hpω (n (m j))).le)
  have hPne : P ω ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hpq
    exact hD.ne' hpq.symm
  exact ⟨lt_of_le_of_ne hP0 hPne.symm,hpq⟩

theorem realL2_inner_integral (X Y : Lp ℝ 2 μ) :
    ⟪X,Y⟫_ℝ = ∫ ω, X ω * Y ω ∂μ := by
  rw [L2.inner_def]
  simp [mul_comm]

theorem realL2_dist_sq_integral (X Y : Lp ℝ 2 μ) :
    dist X Y ^ 2 = (∫ ω, X ω ^ 2 ∂μ) -
      2*(∫ ω, X ω * Y ω ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := by
  have he (Z : Lp ℝ 2 μ) : ‖Z‖^2 = ∫ ω, Z ω ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,realL2_inner_integral]
    simp only [pow_two]
  rw [dist_eq_norm,norm_sub_sq_real,he,he,realL2_inner_integral]


end PositiveHurstFBM

set_option maxHeartbeats 850000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

private theorem actualFast_small (H : PositiveHurst) {s p : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (hLo : -2 ≤ p) (hHi : p ≤ 4) (n : ℕ) :
    fastEndpointR H s n ≤ 1/2 ∧ |(p-1)*fastEndpointR H s n| ≤ 1/2 := by
  have hr := fastEndpointR_pos H s n
  have hr' := (fastEndpointR_le_crossNorm H hs.le n).trans_lt hN
  have hp : |p-1| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨by linarith,?_⟩
  rw [abs_mul,abs_of_pos hr]
  have h := mul_le_mul_of_nonneg_right hp hr.le
  linarith

theorem fastModeMoment_pos (H : PositiveHurst) {s p : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) (hLo : -2 ≤ p) (hHi : p ≤ 4)
    (k : FastDiagonalIndex) : 0 < fastModeMoment H s k p := by
  let a := (fastDiagVariance H s k)⁻¹
  have ha : 0 < a := inv_pos.mpr (fastDiagVariance_pos H hs k)
  rcases k with ⟨e,⟨i,n⟩⟩
  let r := fastEndpointR H s n
  have hr : 0 < r := fastEndpointR_pos H s n
  have hr' : r < 1 := fastEndpointR_lt_one H hs n
  have hk := (actualFast_small H hs hN hLo hHi n).2
  have h1 : |(p-1)*r| < 1 := hk.trans_lt (by norm_num)
  obtain ⟨hp,hm⟩ := abs_lt.mp h1
  have hA : 0 < 1+r := by linarith
  have hB : 0 < 1-r := by linarith
  have hd : 0 < momentPrecision a p := by
    change 0 < momentPrecision (if e then 1+r else 1-r)⁻¹ p
    cases e
    · change 0 < 1-p*(1-(1-r)⁻¹)
      rw [show 1-p*(1-(1-r)⁻¹) = (1+(p-1)*r)/(1-r) by field_simp [hB.ne'] <;> ring]
      exact div_pos (by linarith) hB
    · change 0 < 1-p*(1-(1+r)⁻¹)
      rw [show 1-p*(1-(1+r)⁻¹) = (1-(p-1)*r)/(1+r) by field_simp [hA.ne'] <;> ring]
      exact div_pos (by linarith) hA
  change 0 < ∫ x, (precisionLikelihood a x)^p ∂(gaussianReal 0 1)
  rw [integral_precisionLikelihood_rpow ha hd]
  exact div_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.2 ha) _) (Real.sqrt_pos.2 hd)

def fastPrefixModeMoment (H : PositiveHurst) (s p : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ fastPrefix N, fastModeMoment H s k p

theorem fastPrefixModeMoment_pos (H : PositiveHurst) {s p : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) (hLo : -2 ≤ p) (hHi : p ≤ 4) (N : ℕ) :
    0 < fastPrefixModeMoment H s p N :=
  Finset.prod_pos (fun k _ ↦ fastModeMoment_pos H hs hN hLo hHi k)

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

theorem integral_fastPrefix_eq_modeMoment [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (N : ℕ) (p : ℝ) :
    (∫ ω, (fastLikelihoodPrefix μ G b H s N ω)^p ∂μ) = fastPrefixModeMoment H s p N := by
  simpa [fastPrefixModeMoment] using
    (integral_fastLikelihoodPrefix_mixed μ G b H hs (le_refl N) p 0)

include μ G b in
theorem fastPrefixModeMoment_tendsto [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s p : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8)
    (hLo : -2 ≤ p) (hHi : p ≤ 4) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fastPrefixModeMoment H s p) atTop (𝓝 c) := by
  obtain ⟨c,hc,hProd⟩ := fastMoment_hasProd_positive H hs p (actualFast_small H hs hN hLo hHi)
  refine ⟨c^2,pow_pos hc _,?_⟩
  have hx : Tendsto (fun N : ℕ ↦ (∏ n ∈ Finset.range N, fastFactorMoment H s p n)^2)
      atTop (𝓝 (c^2)) := hProd.tendsto_prod_nat.pow 2
  have he (N : ℕ) : (∏ n ∈ Finset.range N, fastFactorMoment H s p n)^2 =
      fastPrefixModeMoment H s p N :=
    (integral_fastLikelihoodPrefix_rpow μ G b H hs N p).symm.trans
      (integral_fastPrefix_eq_modeMoment μ G b H hs N p)
  exact (tendsto_congr' (Eventually.of_forall he)).1 hx

theorem measurable_fastLikelihoodPrefix (H : PositiveHurst) (s : ℝ) (N : ℕ) :
    Measurable (fastLikelihoodPrefix μ G b H s N) :=
  (fastPrefix N).measurable_fun_prod (fun k _ ↦
    (measurable_precisionLikelihood _).comp (measurable_isonormalSample μ G b _))

theorem fastLikelihood_memLp [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) (N : ℕ) :
    MemLp (fastLikelihoodPrefix μ G b H s N) 2 μ := by
  apply (memLp_two_iff_integrable_sq (measurable_fastLikelihoodPrefix μ G b H s N).aestronglyMeasurable).2
  by_contra h
  have hh := integral_fastPrefix_eq_modeMoment μ G b H hs N 2
  simp only [Real.rpow_two] at hh
  rw [integral_undef h] at hh
  exact (fastPrefixModeMoment_pos H hs hN (by norm_num : (-2 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) ≤ 4) N).ne' hh.symm

def fastInversePrefix (H : PositiveHurst) (s : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (fastLikelihoodPrefix μ G b H s N ω)^(-1 : ℝ) / fastPrefixModeMoment H s (-1) N

theorem measurable_fastInversePrefix (H : PositiveHurst) (s : ℝ) (N : ℕ) :
    Measurable (fastInversePrefix μ G b H s N) := by
  have he : fastInversePrefix μ G b H s N =
      (fun ω ↦ (fastLikelihoodPrefix μ G b H s N ω)⁻¹ / fastPrefixModeMoment H s (-1) N) := by
    funext ω
    unfold fastInversePrefix
    rw [Real.rpow_neg_one]
  rw [he]
  exact (measurable_fastLikelihoodPrefix μ G b H s N).inv.div_const _

theorem integral_fastInversePrefix_sq [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (∫ ω, (fastInversePrefix μ G b H s N ω)^2 ∂μ) =
      fastPrefixModeMoment H s (-2) N / (fastPrefixModeMoment H s (-1) N)^2 := by
  have he (ω : Ω) :
      (fastInversePrefix μ G b H s N ω)^2 =
        (fastLikelihoodPrefix μ G b H s N ω)^(-2 : ℝ) / (fastPrefixModeMoment H s (-1) N)^2 := by
    unfold fastInversePrefix
    rw [div_pow,← Real.rpow_two,← Real.rpow_mul (fastLikelihoodPrefix_pos μ G b H hs N ω).le]
    norm_num
  simp_rw [he]
  rw [integral_div _ (fun ω ↦ (fastLikelihoodPrefix μ G b H s N ω)^(-2 : ℝ)),
    integral_fastPrefix_eq_modeMoment μ G b H hs N (-2)]

theorem fastInversePrefix_memLp [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) (N : ℕ) :
    MemLp (fastInversePrefix μ G b H s N) 2 μ := by
  apply (memLp_two_iff_integrable_sq (measurable_fastInversePrefix μ G b H s N).aestronglyMeasurable).2
  by_contra h
  have hh := integral_fastInversePrefix_sq μ G b H hs N
  rw [integral_undef h] at hh
  have hLo := fastPrefixModeMoment_pos H hs hN (by norm_num : (-2 : ℝ) ≤ -1)
    (by norm_num : (-1 : ℝ) ≤ 4) N
  have hHi := fastPrefixModeMoment_pos H hs hN (le_refl (-2 : ℝ))
    (by norm_num : (-2 : ℝ) ≤ 4) N
  exact (div_pos hHi (pow_pos hLo _)).ne' hh.symm

theorem fastLikelihood_mul_inversePointwise (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (N : ℕ) (ω : Ω) :
    fastLikelihoodPrefix μ G b H s N ω * fastInversePrefix μ G b H s N ω =
      (fastPrefixModeMoment H s (-1) N)⁻¹ := by
  unfold fastInversePrefix
  rw [Real.rpow_neg_one,← mul_div_assoc,mul_inv_cancel₀ (fastLikelihoodPrefix_pos μ G b H hs N ω).ne',
    one_div]

theorem integral_fastInversePrefix_cross [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8)
    {N M : ℕ} (hNM : N ≤ M) :
    (∫ ω, fastInversePrefix μ G b H s N ω * fastInversePrefix μ G b H s M ω ∂μ) =
      ∫ ω, (fastInversePrefix μ G b H s N ω)^2 ∂μ := by
  have hD (J : ℕ) : fastPrefixModeMoment H s (-1) J ≠ 0 :=
    (fastPrefixModeMoment_pos H hs hN (by norm_num) (by norm_num) J).ne'
  have hSplit := Finset.prod_sdiff (f := fun k ↦ fastModeMoment H s k (-1)) (fastPrefix_mono hNM)
  change (∏ k ∈ fastPrefix M \ fastPrefix N, fastModeMoment H s k (-1)) *
    fastPrefixModeMoment H s (-1) N = fastPrefixModeMoment H s (-1) M at hSplit
  have he (ω : Ω) : fastInversePrefix μ G b H s N ω * fastInversePrefix μ G b H s M ω =
      ((fastLikelihoodPrefix μ G b H s N ω)^(-1 : ℝ) *
        (fastLikelihoodPrefix μ G b H s M ω)^(-1 : ℝ)) /
          (fastPrefixModeMoment H s (-1) N * fastPrefixModeMoment H s (-1) M) := by
    unfold fastInversePrefix
    exact div_mul_div_comm _ _ _ _
  simp_rw [he]
  rw [integral_div _ (fun ω ↦ (fastLikelihoodPrefix μ G b H s N ω)^(-1 : ℝ) *
    (fastLikelihoodPrefix μ G b H s M ω)^(-1 : ℝ)),integral_fastLikelihoodPrefix_mixed μ G b H hs hNM (-1) (-1),
    integral_fastInversePrefix_sq μ G b H hs N]
  rw [show (-1 : ℝ)+(-1) = -2 by norm_num] 
  change (fastPrefixModeMoment H s (-2) N *
      (∏ k ∈ fastPrefix M \ fastPrefix N, fastModeMoment H s k (-1))) /
        (fastPrefixModeMoment H s (-1) N * fastPrefixModeMoment H s (-1) M) = _
  field_simp [hD N,hD M]
  first
  | linear_combination (fastPrefixModeMoment H s (-2) N) * hSplit
  | linear_combination (fastPrefixModeMoment H s (-2) N) * (fastPrefixModeMoment H s (-1) N) * hSplit


end PositiveHurstFBM

set_option maxHeartbeats 850000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def fastLikelihoodPrefixLp (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (N : ℕ) : Lp ℝ 2 μ :=
  (fastLikelihood_memLp μ G b H hs hN N).toLp (fastLikelihoodPrefix μ G b H s N)

def fastInversePrefixLp (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (N : ℕ) : Lp ℝ 2 μ :=
  (fastInversePrefix_memLp μ G b H hs hN N).toLp (fastInversePrefix μ G b H s N)

private theorem ae_fastLikelihoodPrefixLp (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) (N : ℕ) :
    fastLikelihoodPrefixLp μ G b H hs hN N =ᵐ[μ] fastLikelihoodPrefix μ G b H s N :=
  (fastLikelihood_memLp μ G b H hs hN N).coeFn_toLp

private theorem ae_fastInversePrefixLp (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) (N : ℕ) :
    fastInversePrefixLp μ G b H hs hN N =ᵐ[μ] fastInversePrefix μ G b H s N :=
  (fastInversePrefix_memLp μ G b H hs hN N).coeFn_toLp

private theorem integral_sq_ae_gap {X : Lp ℝ 2 μ} {f : Ω → ℝ} (h : X =ᵐ[μ] f) :
    (∫ ω, X ω ^ 2 ∂μ) = ∫ ω, f ω ^ 2 ∂μ :=
  integral_congr_ae (h.mono (fun _ he ↦ congrArg (fun x : ℝ ↦ x^2) he))

private theorem integral_mul_ae_gap {X Y : Lp ℝ 2 μ} {f g : Ω → ℝ}
    (hX : X =ᵐ[μ] f) (hY : Y =ᵐ[μ] g) :
    (∫ ω, X ω * Y ω ∂μ) = ∫ ω, f ω * g ω ∂μ :=
  integral_congr_ae (hX.comp₂ (· * ·) hY)

private theorem directPrefix_distance (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) {j k : ℕ} (hjk : j ≤ k) :
    dist (fastLikelihoodPrefixLp μ G b H hs hN j)
      (fastLikelihoodPrefixLp μ G b H hs hN k)^2 =
      fastPrefixModeMoment H s 2 k - fastPrefixModeMoment H s 2 j := by
  have hX := ae_fastLikelihoodPrefixLp μ G b H hs hN j
  have hY := ae_fastLikelihoodPrefixLp μ G b H hs hN k
  have hSq (N : ℕ) :
      (∫ ω, (fastLikelihoodPrefix μ G b H s N ω)^2 ∂μ) = fastPrefixModeMoment H s 2 N := by
    simpa only [Real.rpow_two] using integral_fastPrefix_eq_modeMoment μ G b H hs N 2
  rw [realL2_dist_sq_integral,integral_sq_ae_gap μ hX,integral_sq_ae_gap μ hY,
    integral_mul_ae_gap μ hX hY,integral_fastLikelihoodPrefix_cross μ G b H hs hjk,hSq,hSq]
  ring

private def inverseSecondMoment (H : PositiveHurst) (s : ℝ) (N : ℕ) : ℝ :=
  fastPrefixModeMoment H s (-2) N / (fastPrefixModeMoment H s (-1) N)^2

private theorem inversePrefix_distance (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) {j k : ℕ} (hjk : j ≤ k) :
    dist (fastInversePrefixLp μ G b H hs hN j)
      (fastInversePrefixLp μ G b H hs hN k)^2 =
      inverseSecondMoment H s k - inverseSecondMoment H s j := by
  have hX := ae_fastInversePrefixLp μ G b H hs hN j
  have hY := ae_fastInversePrefixLp μ G b H hs hN k
  have hSq (N : ℕ) :
      (∫ ω, (fastInversePrefix μ G b H s N ω)^2 ∂μ) = inverseSecondMoment H s N :=
    integral_fastInversePrefix_sq μ G b H hs N
  rw [realL2_dist_sq_integral,integral_sq_ae_gap μ hX,integral_sq_ae_gap μ hY,
    integral_mul_ae_gap μ hX hY,integral_fastInversePrefix_cross μ G b H hs hN hjk,hSq,hSq]
  ring

theorem actual_fastLikelihood_positive_L2 (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ P : Lp ℝ 2 μ, Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P) ∧
      ∀ᵐ ω ∂μ, 0 < P ω := by
  obtain ⟨m,hm,hM⟩ := fastPrefixModeMoment_tendsto μ G b H hs hN
    (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)
  obtain ⟨a,ha,hA⟩ := fastPrefixModeMoment_tendsto μ G b H hs hN
    (by norm_num : (-2 : ℝ) ≤ -1) (by norm_num : (-1 : ℝ) ≤ 4)
  obtain ⟨d,hd,hD⟩ := fastPrefixModeMoment_tendsto μ G b H hs hN
    (le_refl (-2 : ℝ)) (by norm_num : (-2 : ℝ) ≤ 4)
  have hE : Tendsto (inverseSecondMoment H s) atTop (𝓝 (d/a^2)) :=
    hD.div (hA.pow 2) (pow_ne_zero _ ha.ne')
  have hDirect := cauchySeq_of_likelihood_distance_sq
    (fastLikelihoodPrefixLp μ G b H hs hN) (fastPrefixModeMoment H s 2) hM
    (fun _ _ h ↦ directPrefix_distance μ G b H hs hN h)
  have hInverse := cauchySeq_of_likelihood_distance_sq
    (fastInversePrefixLp μ G b H hs hN) (inverseSecondMoment H s) hE
    (fun _ _ h ↦ inversePrefix_distance μ G b H hs hN h)
  have hpos (N : ℕ) : ∀ᵐ ω ∂μ, 0 < fastLikelihoodPrefixLp μ G b H hs hN N ω :=
    (ae_fastLikelihoodPrefixLp μ G b H hs hN N).mono (fun ω h ↦ h.symm ▸ fastLikelihoodPrefix_pos μ G b H hs N ω)
  have hEq (N : ℕ) : ∀ᵐ ω ∂μ,
      fastLikelihoodPrefixLp μ G b H hs hN N ω * fastInversePrefixLp μ G b H hs hN N ω =
        (fastPrefixModeMoment H s (-1) N)⁻¹ := by
    filter_upwards [ae_fastLikelihoodPrefixLp μ G b H hs hN N,
      ae_fastInversePrefixLp μ G b H hs hN N] with ω h1 h2
    rw [h1,h2]
    exact fastLikelihood_mul_inversePointwise μ G b H hs N ω
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := positive_likelihood_limit_of_inverse_Cauchy
    (fastLikelihoodPrefixLp μ G b H hs hN) (fastInversePrefixLp μ G b H hs hN)
    (fun N ↦ (fastPrefixModeMoment H s (-1) N)⁻¹)
    hDirect hInverse (inv_pos.mpr ha) (hA.inv₀ ha.ne') hpos hEq
  exact ⟨P,hP,hPQ.mono fun _ hw ↦ hw.1⟩

#print axioms fastLikelihood_memLp
#print axioms integral_fastInversePrefix_cross
#print axioms positive_likelihood_limit_of_inverse_Cauchy
#print axioms actual_fastLikelihood_positive_L2

end PositiveHurstFBM
