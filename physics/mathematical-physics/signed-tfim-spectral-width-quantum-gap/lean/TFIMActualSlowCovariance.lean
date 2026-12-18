import TFIMRegularizedCovariance
import TFIMPositiveObservableWeight
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

theorem gaussianObservableMean_contDiff (B h : N → ℝ) (δ : ℝ)
    (F : (N × ZMod M → Bool) → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (gaussianObservableMean B h δ F) := by
  unfold gaussianObservableMean affineSpinMean
  have W (σ : N × ZMod M → Bool) :
      ContDiff ℝ n (fun x => affineSpinWeight (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) x σ) := by
    unfold affineSpinWeight
    exact (contDiff_const.add ((innerSL ℝ (gaussianGlobalFeature δ σ)).contDiff)).exp
  apply ContDiff.div
  · exact ContDiff.sum (fun σ _ => (W σ).mul contDiff_const)
  · exact ContDiff.sum (fun σ _ => W σ)
  · exact fun x => (affineSpinZ_pos _ _ x).ne'

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]

theorem L2_norm_of_uniform_bound (ν : Measure X) [IsFiniteMeasure ν]
    (u : X → Y) (hu : MemLp u 2 ν) (K : ℝ) (hK : 0 ≤ K) (h : ∀ x, ‖u x‖ ≤ K) :
    ‖hu.toLp u‖ ≤ Real.sqrt (ν Set.univ).toReal * K := by
  rw [Lp.norm_toLp]
  have hE := eLpNorm_le_of_ae_bound (p := (2:ENNReal)) (μ := ν) (f := u)
    (Eventually.of_forall h)
  have hfin : ν Set.univ ^ (2:ENNReal).toReal⁻¹ * ENNReal.ofReal K ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      exact measure_ne_top ν _
    · exact ENNReal.ofReal_ne_top
  have H := ENNReal.toReal_mono hfin hE
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hK] at H
  simpa [Real.sqrt_eq_rpow] using H

set_option maxHeartbeats 4500000 in
theorem gaussianSliceConditionalMeans_centered_weighted
    (P : Matrix N N ℝ) (B h : N → ℝ) (δ η γ c C D : ℝ)
    (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγlt : γ < 2*η)
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (F G : (N → Bool) → ℝ) (hF : ∀ a, |F a| ≤ C) (hG : ∀ a, |G a| ≤ D)
    (k j : ZMod M) (hSolve : ∀ s, s ≠ 0 → ActualScalarGradientAvailable P B h δ γ c s k) :
    let I := N × ZMod M
    let V := finiteTFIMGaussianPotential (M := M) P B h δ
    let ν := gibbsMeasure volume V
    let m := (ν Set.univ).toReal
    let f := gaussianObservableMean B h δ (timeSliceObservable k F)
    let g := gaussianObservableMean B h δ (timeSliceObservable j G)
    [IsFiniteMeasure ν] → 0 < m →
      |(∫ x, f x*g x ∂ν)/m-((∫ x, f x ∂ν)/m)*((∫ x, g x ∂ν)/m)| ≤
        ((2*actualSliceDerivativeConstant N C)*(2*actualSliceDerivativeConstant N D)*
          (Fintype.card N : ℝ)*cycleWeightedRow (2*η) (2*γ) δ/c) *
            Real.exp (-cycleWeightLog k γ δ j) := by
  let I := N × ZMod M
  let X := EuclideanSpace ℝ I
  let V := finiteTFIMGaussianPotential (M := M) P B h δ
  let ν := gibbsMeasure volume V
  let m := (ν Set.univ).toReal
  let f := gaussianObservableMean B h δ (timeSliceObservable k F)
  let g := gaussianObservableMean B h δ (timeSliceObservable j G)
  dsimp only
  intro inst hm
  letI : IsFiniteMeasure ν := inst
  let avg := (∫ x, g x ∂ν)/m
  let G0 := fun x => g x-avg
  let d := fun a : I => cycleWeightLog k γ δ a.2
  let b := fun i : I => EuclideanSpace.single i (1:ℝ)
  let p := fun x => WithLp.toLp 2 (fun i => Real.exp (d i)*dirD (b i) f x)
  let q := fun x => WithLp.toLp 2 (fun i => Real.exp (-d i)*dirD (b i) G0 x)
  let R := cycleWeightedRow (2*η) (2*γ) δ
  let CN := (Fintype.card N : ℝ)*R
  let C0 := (2*actualSliceDerivativeConstant N C)
  let D0 := (2*actualSliceDerivativeConstant N D)
  let E0 := Real.exp (-cycleWeightLog k γ δ j)
  let K1 := C0*Real.sqrt CN
  let K2 := D0*Real.sqrt CN * E0
  have hf : ContDiff ℝ 1 f := gaussianObservableMean_contDiff B h δ _ 1
  have hg : ContDiff ℝ 1 g := gaussianObservableMean_contDiff B h δ _ 1
  have h0 : ContDiff ℝ 1 G0 := hg.sub contDiff_const
  have hfg (x : X) : |f x| ≤ C := gaussianObservableMean_abs_le B h δ C _ (fun σ => hF _) x
  have hgg (x : X) : |g x| ≤ D := gaussianObservableMean_abs_le B h δ D _ (fun σ => hG _) x
  have hDeriv (i : I) (x : X) : dirD (b i) G0 x = dirD (b i) g x := by
    change dirD (b i) (g - (fun _ : X => avg)) x = _
    unfold dirD
    rw [fderiv_sub (hg.differentiable le_rfl x) (differentiableAt_const _)]
    simp only [ContinuousLinearMap.sub_apply]
    rw [show (fun _ : X => avg) = Function.const X avg from rfl, fderiv_const]
    simp
  have hR : 0 ≤ R := by
    unfold R cycleWeightedRow
    have hDen1 : 0 < (2*(2*η)-2*γ)*δ/2 := div_pos (mul_pos (by linarith) hδ) (by norm_num)
    have hDen2 : 0 < (2*(2*η)+2*γ)*δ/2 := by positivity
    have s1 := Real.sinh_pos_iff.mpr hDen1
    have s2 := Real.sinh_pos_iff.mpr hDen2
    positivity
  have hCN : 0 ≤ CN := mul_nonneg (by positivity) hR
  have hC0 : 0 ≤ C0 := by unfold C0 actualSliceDerivativeConstant; positivity
  have hD0 : 0 ≤ D0 := by unfold D0 actualSliceDerivativeConstant; positivity
  have hK1 : 0 ≤ K1 := mul_nonneg hC0 (Real.sqrt_nonneg _)
  have hK2 : 0 ≤ K2 := mul_nonneg (mul_nonneg hD0 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hp (x : X) : ‖p x‖ ≤ K1 := by
    apply le_of_sq_le_sq _ hK1
    rw [EuclideanSpace.norm_sq_eq]
    simp only [p,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,mul_pow,← Real.exp_nat_mul]
    have he (i : I) : (2:ℝ)*d i = 2*cycleWeightLog k γ δ i.2 := rfl
    simp only [Nat.cast_ofNat,he]
    change (∑ a : N × ZMod M, _) ≤ _
    rw [Fintype.sum_prod_type]
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset N)) (fun i _ =>
      gaussianSliceObservable_positiveWeightedGradient_L2 B h δ C η γ hC F hF hη hB hδ hγ hγlt x k i)
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hSum
    have hEq : (∑ i : N, ∑ j : ZMod M, Real.exp (2 * cycleWeightLog k γ δ j) *
        dirD (b (i,j)) f x ^ 2) = ∑ i : N, ∑ j : ZMod M,
          dirD (b (i,j)) f x ^ 2*Real.exp (2*cycleWeightLog k γ δ j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hEq]
    calc
      _ ≤ (Fintype.card N : ℝ)*(C0^2*R) := hSum
      _ = _ := by unfold K1; simp only [mul_pow,Real.sq_sqrt hCN]; unfold CN; ring
  have hq (x : X) : ‖q x‖ ≤ K2 := by
    apply le_of_sq_le_sq _ hK2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [q,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,mul_pow,← Real.exp_nat_mul,hDeriv]
    have he (i : I) : (2:ℝ)*-d i = -2*cycleWeightLog k γ δ i.2 := by unfold d; ring
    simp only [Nat.cast_ofNat,he]
    change (∑ a : N × ZMod M, _) ≤ _
    rw [Fintype.sum_prod_type]
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset N)) (fun i _ =>
      gaussianSliceObservable_weightedGradient_L2 B h δ D η γ hD G hG hη hB hδ hγ hγlt x j k i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
    have hEq : (∑ i : N, ∑ j₁ : ZMod M, Real.exp (-2 * cycleWeightLog k γ δ j₁) *
        dirD (b (i,j₁)) g x ^ 2) = ∑ i : N, ∑ j₁ : ZMod M,
          dirD (b (i,j₁)) g x ^ 2*Real.exp (-2*cycleWeightLog k γ δ j₁) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hEq]
    calc
      _ ≤ (Fintype.card N : ℝ)*(D0^2*R*Real.exp (-2*cycleWeightLog k γ δ j)) := hSum
      _ = _ := by
        unfold K2; simp only [mul_pow,Real.sq_sqrt hCN]
        have hE : E0^2 = Real.exp (-2*cycleWeightLog k γ δ j) := by
          unfold E0
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hE]
        unfold CN
        ring
  have hpC : Continuous p := (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i =>
    continuous_const.mul ((dirD_contDiff (b i) _ hf (m := 0) (by norm_num)).continuous)))
  have hqC : Continuous q := (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i =>
    continuous_const.mul ((dirD_contDiff (b i) _ h0 (m := 0) (by norm_num)).continuous)))
  have hfL : MemLp f 2 ν := MemLp.of_bound hf.continuous.aestronglyMeasurable C
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfg x))
  have hpL : MemLp p 2 ν := MemLp.of_bound hpC.aestronglyMeasurable K1 (Eventually.of_forall hp)
  have hqL : MemLp q 2 ν := MemLp.of_bound hqC.aestronglyMeasurable K2 (Eventually.of_forall hq)
  have hpN := L2_norm_of_uniform_bound ν p hpL K1 hK1 hp
  have hqN := L2_norm_of_uniform_bound ν q hqL K2 hK2 hq
  have gI := (integrable_const D (μ := ν)).mono' hg.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hgg x))
  have hAvg : (∫ x, G0 x ∂ν) = 0 := by
    unfold G0
    rw [integral_sub gI (integrable_const avg),integral_const,smul_eq_mul,Measure.real]
    change (∫ x, g x ∂ν) - m * ((∫ x, g x ∂ν)/m) = 0
    rw [mul_comm m, div_mul_cancel₀ _ hm.ne',sub_self]
  let K := D+|avg|+2*Real.sqrt δ*D
  have hK : 0 ≤ K := by unfold K; positivity
  have hGB (x : X) : |G0 x| ≤ K := by
    exact (abs_sub _ _).trans (by unfold K; nlinarith [hgg x,mul_nonneg (Real.sqrt_nonneg δ) hD])
  have hGDB (i : I) (x : X) : |dirD (b i) G0 x| ≤ K := by
    rw [hDeriv]
    have H : |dirD (b i) g x| ≤ Real.sqrt δ*(2*D) := by
      have Hs (r : Bool) : |spinValue r| = 1 := by cases r <;> simp [spinValue]
      unfold b g
      rw [gaussianObservableMean_actualDerivative, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have h1 := gaussianObservableMean_abs_le B h δ D
        (fun σ => timeSliceObservable j G σ*spinValue (σ i))
        (fun σ => by rw [abs_mul,Hs,mul_one]; exact hG _) x
      have h2 := gaussianObservableMean_abs_le B h δ D (timeSliceObservable j G) (fun σ => hG _) x
      have h3 := gaussianObservableMean_abs_le B h δ 1 (fun σ => spinValue (σ i))
        (fun σ => (Hs _).le) x
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ D + D*1 := add_le_add h1 (by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hD)
        _ = _ := by ring
    exact H.trans (by unfold K; nlinarith [abs_nonneg avg])
  have hCov := actualCenteredCovariance_weighted_bound P B h δ γ c hc k hSolve f G0 hf h0 K hK
    hGB hGDB hAvg hfL hpL hqL
  have hCov' : |∫ x, f x*G0 x ∂ν| ≤ m*(K1*K2)/c := by
    refine hCov.trans ?_
    have hB := mul_le_mul hpN hqN (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hK1)
    apply (div_le_div_of_nonneg_right hB hc.le).trans
    have hM : ((ν Set.univ).toReal) = m := rfl
    rw [hM,show (Real.sqrt m*K1)*(Real.sqrt m*K2) = m*(K1*K2) by
      calc
        _ = (Real.sqrt m)^2*(K1*K2) := by ring
        _ = _ := by rw [Real.sq_sqrt hm.le]]
  have fI := hfL.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have fgI : Integrable (fun x => f x*g x) ν :=
    gI.bdd_mul' hf.continuous.aestronglyMeasurable (Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs] using hfg x))
  have hEq : (∫ x, f x*G0 x ∂ν) = (∫ x, f x*g x ∂ν) - avg*(∫ x, f x ∂ν) := by
    simp only [G0,mul_sub,mul_comm (f _) avg]
    rw [integral_sub fgI (fI.const_mul avg),integral_const_mul]
  change |(∫ x, f x*g x ∂ν)/m-(∫ x, f x ∂ν)/m*avg| ≤ _
  rw [show (∫ x, f x*g x ∂ν)/m-(∫ x, f x ∂ν)/m*avg =
    (∫ x, f x*G0 x ∂ν)/m by rw [hEq]; ring, abs_div, abs_of_nonneg hm.le]
  apply (div_le_iff₀ hm).2
  refine hCov'.trans ?_
  have hKbig : K1*K2 = C0*D0*CN*E0 := by
    unfold K1 K2
    calc
      _ = C0*D0*((Real.sqrt CN)^2)*E0 := by ring
      _ = _ := by rw [Real.sq_sqrt hCN]
  rw [hKbig]
  unfold CN C0 D0 E0 R
  exact le_of_eq (by ring)

#print axioms gaussianSliceConditionalMeans_centered_weighted
end SignedTFIM
