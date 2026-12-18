import TFIMNoncompactTesting
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

set_option maxHeartbeats 2000000 in
theorem actualCenteredCovariance_weighted_bound
    (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ c : ℝ) (hc : 0 < c) (l : ZMod M)
    (hSolve : ∀ s, s ≠ 0 → ActualScalarGradientAvailable P B h δ γ c s l)
    (F G : EuclideanSpace ℝ (N × ZMod M) → ℝ) (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (C : ℝ) (hC : 0 ≤ C) (hGbd : ∀ x, |G x| ≤ C)
    (hDGbd : ∀ i x, |dirD (EuclideanSpace.single i (1:ℝ)) G x| ≤ C) :
    let I := N × ZMod M
    let X := EuclideanSpace ℝ I
    let V := finiteTFIMGaussianPotential (M := M) P B h δ
    let ν := gibbsMeasure volume V
    let d := fun a : I => cycleWeightLog l γ δ a.2
    let b := fun i : I => EuclideanSpace.single i (1:ℝ)
    let f := fun x => WithLp.toLp 2 (fun i => Real.exp (d i)*dirD (b i) F x)
    let g := fun x => WithLp.toLp 2 (fun i => Real.exp (-d i)*dirD (b i) G x)
    [IsFiniteMeasure ν] → (∫ x, G x ∂ν) = 0 →
    ∀ (hFLp : MemLp F 2 ν) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν),
      |∫ x, F x*G x ∂ν| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ / c := by
  let I := N × ZMod M
  let X := EuclideanSpace ℝ I
  let V := finiteTFIMGaussianPotential (M := M) P B h δ
  let ν := gibbsMeasure volume V
  let d := fun a : I => cycleWeightLog l γ δ a.2
  let b := fun i : I => EuclideanSpace.single i (1:ℝ)
  let f := fun x => WithLp.toLp 2 (fun i => Real.exp (d i)*dirD (b i) F x)
  let g := fun x => WithLp.toLp 2 (fun i => Real.exp (-d i)*dirD (b i) G x)
  dsimp only
  intro inst hG0 hFLp hf hg
  letI : IsFiniteMeasure ν := inst
  have hV : ContDiff ℝ 1 V := actualGaussianPotential_contDiff_all P B h δ 1
  have hGLp : MemLp G 2 ν := MemLp.of_bound hG.continuous.aestronglyMeasurable C (by
    filter_upwards with x; simpa only [Real.norm_eq_abs] using hGbd x)
  let Gp := hGLp.toLp G
  let Fp := hFLp.toLp F
  let s := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hs (n : ℕ) : s n ≠ 0 := by unfold s; positivity
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  have H (n : ℕ) := hSolve (s n) (hs n) F hF hFLp hf
  choose a ha hWeak z hz hAz using H
  have hSpan : Submodule.span ℝ (Set.range b) = ⊤ := by
    have he : b = EuclideanSpace.basisFun I ℝ := by
      funext i
      exact (EuclideanSpace.basisFun_apply I ℝ i).symm
    rw [he]
    exact (EuclideanSpace.basisFun I ℝ).toBasis.span_eq
  have hCen : (∫ x, Gp x ∂ν) = 0 := (integral_congr_ae hGLp.coeFn_toLp).trans hG0
  have hInt := (Lp.memLp Gp).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have h0 := gibbsResolvent_mass_zero_centered volume b hSpan V hV atTop s hs hs0
    Fp Gp hInt hCen a ha hWeak
  have hMassEq (n : ℕ) : s n * ⟪(a n).fst,Gp⟫_ℝ =
      s n * (∫ x, (a n).fst x * G x ∂ν) := by
    rw [L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hGLp.coeFn_toLp] with x hx
    change Gp x = G x at hx
    rw [hx, real_inner_comm]
    rfl
  have hPair (n : ℕ) : (∫ x, F x*G x ∂ν) - s n * ⟪(a n).fst,Gp⟫_ℝ =
      ⟪z n,hg.toLp g⟫_ℝ := by
    have hh := scalarClosedWeak_test_bounded ν b (a n).fst Fp (a n).snd (s n)
      (hWeak n) G hG C hC hGbd hDGbd
    have hfEq : (∫ x, Fp x*G x ∂ν) = ∫ x, F x*G x ∂ν := by
      apply integral_congr_ae
      filter_upwards [hFLp.coeFn_toLp] with x hx
      change Fp x = F x at hx
      rw [hx]
    rw [hfEq, ← hMassEq] at hh
    rw [L2_vec_pairing_components, ← hh, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [hAz n,hg.coeFn_toLp] with x hx hy
    change (a n).snd x i*dirD (b i) G x = z n x i*(hg.toLp g) x i
    rw [hy, ← hx i]
    change _ = (Real.exp (d i)*(a n).snd x i)*(Real.exp (-d i)*dirD (b i) G x)
    have hProd : Real.exp (d i)*Real.exp (-d i) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = (Real.exp (d i)*Real.exp (-d i))*((a n).snd x i*dirD (b i) G x) := by rw [hProd,one_mul]
      _ = _ := by ring
  have hBound (n : ℕ) :
      |(∫ x, F x*G x ∂ν) - s n * ⟪(a n).fst,Gp⟫_ℝ| ≤ ‖hf.toLp f‖*‖hg.toLp g‖/c := by
    rw [hPair,← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (‖hf.toLp f‖/c)*‖hg.toLp g‖ :=
         mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).2 (by simpa only [mul_comm] using hz n)) (norm_nonneg _)
      _ = _ := by ring
  have hlim := (tendsto_const_nhds (x := ∫ x, F x*G x ∂ν)).sub h0
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim.abs (Eventually.of_forall hBound)

#print axioms actualCenteredCovariance_weighted_bound
end SignedTFIM
