import MZSingleDatumStrong

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem finiteFeedbackFamily.primitive_tendsto
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ}
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (f : F2 T) {t : ℝ} (ht : t∈Icc 0 T)
    {α : Type*} {l : Filter α} {a : α → Friction}
    (ha : Tendsto (fun n => (a n).1) l atTop) :
    Tendsto (fun n => ((a n).1:ℂ) • primitive (extendHorizon T (A.R (a n) f)) t)
      l (𝓝 (primitive (extendHorizon T f) t)) := by
  let q := fun n => A.C (a n) f
  let r := fun n => A.R (a n) f
  let j := J.toContinuousLinearMap
  let B := generatorLaplaceOne U hU hc hu h0
  let BJ := B.comp j
  let P := fun (v : F2 T) => primitive (extendHorizon T v) t
  have hq : Tendsto q l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh : Tendsto (fun n => Real.sqrt (2*(a n).1)) l atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [tendsto_atTop.mp ha (b^2)] with n hn
      by_contra! hh
      have hp := Real.sqrt_nonneg (2*(a n).1)
      have hpos : 0 < (a n).1 := (a n).2
      have hsq := Real.sq_sqrt (show 0≤2*(a n).1 by linarith)
      have hsqb : (Real.sqrt (2*(a n).1))^2 < b^2 := (sq_lt_sq₀ hp (hp.trans hh.le)).mpr hh
      nlinarith
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => A.boundC _ _)
      (by simpa using (tendsto_inv_atTop_zero.comp hh).mul_const ‖f‖)
  have hr : Tendsto (fun n => P (r n)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv := (tendsto_inv_atTop_zero.comp ha).const_mul (Real.sqrt T * ‖f‖)
    have hB : ∀ n, ‖P (r n)‖≤(Real.sqrt T*‖f‖)*(a n).1⁻¹ := by
      intro n
      calc
        _ ≤ Real.sqrt T*‖r n‖ := primitive_norm_horizon T _ t ht
        _ ≤ Real.sqrt T*((a n).1⁻¹*‖f‖) :=
          mul_le_mul_of_nonneg_left (A.boundR _ _) (Real.sqrt_nonneg _)
        _ = _ := by ring
    exact squeeze_zero (fun _ => norm_nonneg _) hB (by simpa using hv)
  have hqp : Tendsto (fun n => primitive (q n) t) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hq ⊢
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hq.mul_const t)
    intro n
    unfold primitive
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖q n‖)
      (fun s _ => (q n).norm_coe_le_norm s)).trans_eq
    simp [abs_of_nonneg ht.1]
  let X := fun n => primitive (q n) t+j (P (r n))
  have hX : Tendsto X l (𝓝 0) := by
    simpa [X,Function.comp_def] using hqp.add (j.continuous.tendsto (0:E) |>.comp hr)
  have hqt : Tendsto (fun n => q n t) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at *
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (q n).norm_coe_le_norm t) hq
  let y := fun n => ((a n).1:ℂ) • P (r n)-P f
  have he : ∀ n, BJ (y n)=B (X n)-X n-B (q n t) := by
    intro n
    have h := A.zero_init (a n) f
    have hG := h.2.2.2.2.2 t ht
    rw [primitive_add_observed J t ht.1 _ _ h.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (locInt_interval _ h.2.2.1 0 t))] at hG
    have hG' : InGeneratorGraph U (X n) (q n t+j (y n)) := by
      simpa only [X,y,q,r,P,j,sub_zero] using hG
    have hv : B (X n-(q n t+j (y n)))=X n := by
      simpa only [B,generatorLaplaceOne_apply,one_smul] using
        actual_laplace_recovers_generator_pair U hU hc hu h0 (1:ℂ) (by norm_num) hG'
    change B (j (y n))=_
    rw [map_sub B (X n),map_add B (q n t)] at hv
    calc
      _ = B (X n)-B (q n t)- (B (X n)-(B (q n t)+B (j (y n)))) := by abel
      _ = _ := by rw [hv]; abel
  have hBX : Tendsto (fun n => B (X n)) l (𝓝 0) := by
    simpa [Function.comp_def] using (B.continuous.tendsto (0:H)).comp hX
  have hBq : Tendsto (fun n => B (q n t)) l (𝓝 0) := by
    simpa [Function.comp_def] using (B.continuous.tendsto (0:H)).comp hqt
  have hZ : Tendsto (fun n => BJ (y n)) l (𝓝 (BJ 0)) := by
    simp only [map_zero]
    simpa only [he,sub_zero] using (hBX.sub hX).sub hBq
  have hind := (LinearMap.isClosedEmbedding_of_injective
    (f:=BJ.toLinearMap) (LinearMap.ker_eq_bot.mpr ((generatorLaplaceOne_injective U hU hc hu h0).comp J.injective))).isInducing
  have hy : Tendsto y l (𝓝 0) := hind.tendsto_nhds_iff.mpr hZ
  simpa only [y,P,r,sub_add_cancel,zero_add] using hy.add (tendsto_const_nhds (x:=P f))

#print axioms finiteFeedbackFamily.primitive_tendsto
end MZResidue
