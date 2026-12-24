import LiebActualFillerMarginals

/-! The actual shrinking diagonal-tube kinetic cost from Lemma 5.
No continuity of the tube mass is assumed: the strong L² gradient
convergence and the localized zero-set condition imply it by DCT. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def tubeWeight {X : Type*} (R : X→ℝ) (ell : ℝ) (x : X) : ℝ :=
  if R x≤2*ell then 1 else 0

theorem actual_shrinking_tube_kinetic
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    (μ : Measure X) (R : X→ℝ) (hR : Measurable R) (hR₀ : ∀ x,0≤R x)
    (ell : ℕ→ℝ) (hℓ : Tendsto ell atTop (𝓝 0))
    (W : X→G) (V : ℕ→X→G)
    (hW : AEStronglyMeasurable W μ) (hV : ∀ n,AEStronglyMeasurable (V n) μ)
    (hWI : Integrable (fun x=>‖W x‖^2) μ)
    (hVI : ∀ n,Integrable (fun x=>‖V n x‖^2) μ)
    (hDiff : ∀ n,Integrable (fun x=>‖V n x-W x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖V n x-W x‖^2 ∂μ) atTop (𝓝 0))
    (hZero : ∀ᵐ x ∂μ,R x=0→W x=0) :
    Tendsto (fun n=>∫ x,(tubeWeight R (ell n) x*‖V n x‖)^2 ∂μ) atTop (𝓝 0) := by
  let a (n : ℕ) := tubeWeight R (ell n)
  have hA (n) : AEStronglyMeasurable (a n) μ := by
    apply Measurable.aestronglyMeasurable
    exact measurable_const.ite (measurableSet_le hR measurable_const) measurable_const
  have h01 (n x) : 0≤a n x ∧ a n x≤1 := by
    unfold a tubeWeight
    split_ifs <;> norm_num
  have hlim : ∀ᵐ x ∂μ,W x=0 ∨ Tendsto (fun n=>a n x) atTop (𝓝 0) := by
    filter_upwards [hZero] with x hx
    by_cases hr : R x=0
    · exact Or.inl (hx hr)
    · have hpos : 0<R x := lt_of_le_of_ne (hR₀ x) (Ne.symm hr)
      right
      have he : ∀ᶠ n in atTop,2*ell n<R x := by
        have hh : Tendsto (fun n=>2*ell n) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul hℓ
        exact hh.eventually (gt_mem_nhds hpos)
      apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
      filter_upwards [he] with n hlt
      simp [a,tubeWeight,not_le.mpr hlt]
  exact actual_weighted_gradient_vanishes_by_locality μ a W V hA hW hV h01 hlim hWI hVI hDiff hStrong

theorem actual_tube_Poincare_scaled_and_cutoff
    (ell E M B G : ℕ→ℝ) (C K : ℝ)
    (hℓ : ∀ n,0<ell n) (hℓlim : Tendsto ell atTop (𝓝 0))
    (hC : 0≤C) (hK : 0≤K)
    (hE : ∀ n,0≤E n) (hElim : Tendsto E atTop (𝓝 0))
    (hM : ∀ n,0≤M n)
    (hPoincare : ∀ n,M n≤C*(ell n)^2*E n)
    (hB : ∀ n,0≤B n ∧ B n≤M n)
    (hG : ∀ n,0≤G n ∧ G n≤2*E n+2*K^2*(M n/(ell n)^2)) :
    Tendsto M atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
      Tendsto (fun n=>B n/(ell n)^2) atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 0) := by
  have hScaled (n) : M n/(ell n)^2≤C*E n := by
    apply (div_le_iff₀ (sq_pos_of_pos (hℓ n))).mpr
    calc
      _≤C*(ell n)^2*E n := hPoincare n
      _=_ := by ring
  have hCLim : Tendsto (fun n=>C*E n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul hElim
  have hScaleLim := squeeze_zero (fun n=>div_nonneg (hM n) (sq_nonneg _)) hScaled hCLim
  have hMLim : Tendsto M atTop (𝓝 0) := by
    have he : Tendsto (fun n=>C*(ell n)^2*E n) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_mul] using
        ((tendsto_const_nhds (x:=C)).mul (hℓlim.pow 2)).mul hElim
    exact squeeze_zero hM hPoincare he
  have hBLim : Tendsto B atTop (𝓝 0) := squeeze_zero (fun n=>(hB n).1) (fun n=>(hB n).2) hMLim
  have hBS : Tendsto (fun n=>B n/(ell n)^2) atTop (𝓝 0) :=
    squeeze_zero (fun n=>div_nonneg (hB n).1 (sq_nonneg _))
      (fun n=>div_le_div_of_nonneg_right (hB n).2 (sq_nonneg _)) hScaleLim
  have hGLim : Tendsto (fun n=>2*E n+2*K^2*(M n/(ell n)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hElim).add
      ((tendsto_const_nhds (x:=2*K^2)).mul hScaleLim)
  exact ⟨hMLim,hBLim,hBS,squeeze_zero (fun n=>(hG n).1) (fun n=>(hG n).2) hGLim⟩

theorem actual_exchange_odd_mean_zero
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (e : X≃ᵐ X) (hMP : MeasurePreserving e μ μ)
    (f : X→G) (hOdd : ∀ᵐ x ∂μ,f (e x)=-f x) :
    (∫ x,f x ∂μ)=0 := by
  have h := hMP.integral_comp' f
  have hNeg : (∫ x,f (e x) ∂μ)=-(∫ x,f x ∂μ) := by
    calc
      _ = ∫ x,-f x ∂μ := integral_congr_ae hOdd
      _ = _ := integral_neg _
  have hz : (∫ x,f x ∂μ)=-(∫ x,f x ∂μ) := h.symm.trans hNeg
  have h2 : (2:ℝ) • (∫ x,f x ∂μ)=0 := by
    rw [two_smul,←eq_neg_iff_add_eq_zero]
    exact hz
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

#print axioms actual_shrinking_tube_kinetic
#print axioms actual_tube_Poincare_scaled_and_cutoff
#print axioms actual_exchange_odd_mean_zero
end
end LiebFiniteSpinSewing
