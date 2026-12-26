import KleinGordonAnalyticConvolution

open scoped ENNReal NNReal
open Finset MeasureTheory intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem borelFold_low_zero (U : ℕ→Fourier) (j m : ℕ) (h : m+1<j) : borelFold U j m=0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    have hj : 0<j := by omega
    cases j with
    | zero => omega
    | succ j =>
      simp only [borelFold,borelConvolution]
      apply Finset.sum_eq_zero
      intro i hi
      have him := Finset.mem_range.mp hi
      rw [ih (m-1-i) (by omega),mul_zero]

theorem borelFold_norm_summable (U : ℕ→Fourier) (B R r : ℝ) (hB : 0≤B) (hR : 0<R)
    (hr : 0≤r) (hrR : R*r<1) (hU : ∀ m,fourierL1 (U m)≤B*R^m) (j : ℕ) :
    Summable (fun m=>fourierL1 (borelFold U j m)*r^m) := by
  have hGeom : Summable (fun m : ℕ=>(B/R)^j*R*(R*r)^m) :=
    (summable_geometric_of_lt_one (by positivity) hrR).mul_left ((B/R)^j*R)
  apply hGeom.of_nonneg_of_le (fun _=>mul_nonneg (fourierL1_nonneg _) (by positivity))
  intro m
  refine (mul_le_mul_of_nonneg_right (borelFold_envelope U B R hB hR hU j m) (by positivity)).trans_eq ?_
  unfold coeffEnvelope
  rw [pow_succ R,mul_pow]
  ring

/-- Genuine iterated straight-segment integrals in the actual Wiener space. -/
noncomputable def analyticBorelFold (u : ℂ→Wiener) (j : ℕ) : ℂ→Wiener :=
  match j with
  | 0 => fun _=>0
  | 1 => u
  | j+2 => fun z=>∫ t : ℝ in 0..1,z • wienerConvolution (u ((t:ℂ)*z)) (analyticBorelFold u (j+1) (((1-t:ℝ):ℂ)*z))

theorem actual_borelFold_integral (U : ℕ→Fourier) (B R : ℝ) (hB : 0≤B) (hR : 0<R)
    (hU : ∀ m,fourierL1 (U m)≤B*R^m) (j : ℕ) (z : ℂ) (hz : R*‖z‖<1) :
    wienerTaylor (borelFold U j) z=analyticBorelFold (wienerTaylor U) j z := by
  induction j generalizing z with
  | zero => simp [borelFold,wienerTaylor,toWiener_zero,analyticBorelFold]
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [borelFold,analyticBorelFold]
      have hs : Summable (fun m=>fourierL1 (U m)*‖z‖^m) := by
        simpa [borelFold] using borelFold_norm_summable U B R ‖z‖ hB hR (norm_nonneg _) hz hU 1
      rw [analytic_borel_convolution_eq_segment U (borelFold U (j+1)) z hs (borelFold_norm_summable U B R ‖z‖ hB hR (norm_nonneg _) hz hU _)]
      unfold segmentIntegral
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      have hnorm : ‖((1-t:ℝ):ℂ)*z‖≤‖z‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.2] : 0≤1-t)]
        exact (mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1-t≤1) (norm_nonneg z)).trans_eq (one_mul _)
      dsimp only
      rw [ih _ ((mul_le_mul_of_nonneg_left hnorm hR.le).trans_lt hz)]

noncomputable def nonlinearPair (c : ℕ→ℂ) (U : ℕ→Fourier) (z : ℂ) (p : ℕ×ℕ) : Wiener :=
  if 3≤p.2 ∧ Odd p.2 then c p.2 • (z^p.1 • toWiener (borelFold U p.2 p.1)) else 0

theorem nonlinearPair_summable (c : ℕ→ℂ) (U : ℕ→Fourier) (B R C q : ℝ)
    (hB : 0≤B) (hR : 0<R) (hC : 0≤C) (hq : 0≤q) (hsmall : q*B/R≤1/2)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (hU : ∀ m,fourierL1 (U m)≤B*R^m)
    (z : ℂ) (hz : R*‖z‖<1) : Summable (fun p=>‖nonlinearPair c U z p‖) := by
  have hqa : 0≤q*B/R := by positivity
  have hqg : Summable (fun j : ℕ=>(q*B/R)^j) := summable_geometric_of_lt_one hqa (by linarith)
  have hrg : Summable (fun m : ℕ=>(R*‖z‖)^m) := summable_geometric_of_lt_one (by positivity) hz
  have hpair := (summable_norm_prod hrg hqg (fun _=>by positivity) (fun _=>by positivity)).mul_left (C*R)
  apply hpair.of_nonneg_of_le (fun _=>norm_nonneg _) 
  intro p
  unfold nonlinearPair
  split_ifs with hp
  · rw [norm_smul,norm_smul,norm_pow,toWiener_norm]
    have hf := borelFold_envelope U B R hB hR hU p.2 p.1
    refine (mul_le_mul (hc p.2 hp.1 hp.2) (mul_le_mul_of_nonneg_left hf (by positivity)) (mul_nonneg (by positivity) (fourierL1_nonneg _)) (by positivity)).trans_eq ?_
    unfold coeffEnvelope
    rw [show q*B/R=q*(B/R) by ring,mul_pow,mul_pow,pow_succ R]
    ring
  · rw [norm_zero]
    positivity

theorem nonlinearPair_sum_j (c : ℕ→ℂ) (U : ℕ→Fourier) (z : ℂ) (m : ℕ) :
    (∑' j,nonlinearPair c U z (m,j))=z^m • toWiener (borelSource c U m) := by
  rw [tsum_eq_sum (s:=Finset.range (m+2))]
  · rw [borelSource,toWiener_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold nonlinearPair
    split_ifs with hJ
    · rw [toWiener_scalar,smul_comm]
    · simp [toWiener_zero]
  · intro j hj
    have h : m+1<j := by
      by_contra hn
      exact hj (Finset.mem_range.mpr (by omega))
    unfold nonlinearPair
    split_ifs
    · rw [borelFold_low_zero U j m h,toWiener_zero,smul_zero,smul_zero]
    · rfl

theorem nonlinearPair_sum_m (c : ℕ→ℂ) (U : ℕ→Fourier) (z : ℂ) (j : ℕ)
    (hS : Summable (fun m=>‖z^m • toWiener (borelFold U j m)‖)) :
    (∑' m,nonlinearPair c U z (m,j))=(if 3≤j ∧ Odd j then c j • wienerTaylor (borelFold U j) z else 0) := by
  unfold nonlinearPair
  split_ifs with hJ
  · unfold wienerTaylor
    exact ((ContinuousLinearMap.lsmul ℂ ℂ (c j) : Wiener →L[ℂ] Wiener).map_tsum hS.of_norm).symm
  · simp

noncomputable def nonlinearAnalyticSource (c : ℕ→ℂ) (u : ℂ→Wiener) (z : ℂ) : Wiener :=
    ∑' j,(if 3≤j ∧ Odd j then c j • analyticBorelFold u j z else 0)

/-- Every odd analytic nonlinearity term is present in the genuine integral
source; the degree/power exchange is justified by an absolutely summable
pair-indexed family. -/
theorem full_nonlinear_borel_source_integral (c : ℕ→ℂ) (U : ℕ→Fourier) (B R C q : ℝ)
    (hB : 0≤B) (hR : 0<R) (hC : 0≤C) (hq : 0≤q) (hsmall : q*B/R≤1/2)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (hU : ∀ m,fourierL1 (U m)≤B*R^m)
    (z : ℂ) (hz : R*‖z‖<1) :
    wienerTaylor (borelSource c U) z=nonlinearAnalyticSource c (wienerTaylor U) z := by
  have hp := (nonlinearPair_summable c U B R C q hB hR hC hq hsmall hc hU z hz).of_norm
  have h1 : (∑' p : ℕ×ℕ,nonlinearPair c U z p)=wienerTaylor (borelSource c U) z := by
    rw [hp.tsum_prod' (fun m=>hp.prod_factor m)]
    simp only [nonlinearPair_sum_j,wienerTaylor]
  have h2 : (∑' p : ℕ×ℕ,nonlinearPair c U z p)=nonlinearAnalyticSource c (wienerTaylor U) z := by
    rw [←(Equiv.prodComm ℕ ℕ).tsum_eq (nonlinearPair c U z)]
    have hps : Summable (fun p : ℕ×ℕ=>nonlinearPair c U z (p.2,p.1)) := hp.prod_symm
    change (∑' p : ℕ×ℕ,nonlinearPair c U z (p.2,p.1))=_
    rw [hps.tsum_prod' (fun j=>hps.prod_factor j)]
    unfold nonlinearAnalyticSource
    apply tsum_congr
    intro j
    rw [nonlinearPair_sum_m]
    · rw [actual_borelFold_integral U B R hB hR hU j z hz]
    · exact taylor_norm_summable_le (borelFold U j) ‖z‖ z le_rfl
        (borelFold_norm_summable U B R ‖z‖ hB hR (norm_nonneg _) hz hU j)
  exact h1.symm.trans h2

theorem nonlinear_analytic_source_norm_summable (c : ℕ→ℂ) (U : ℕ→Fourier) (B R C q : ℝ)
    (hB : 0≤B) (hR : 0<R) (hC : 0≤C) (hq : 0≤q) (hsmall : q*B/R≤1/2)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (hU : ∀ m,fourierL1 (U m)≤B*R^m)
    (z : ℂ) (hz : R*‖z‖<1) : Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold (wienerTaylor U) j z else 0‖) := by
  have hp := nonlinearPair_summable c U B R C q hB hR hC hq hsmall hc hU z hz
  have hps : Summable (fun p : ℕ×ℕ=>‖nonlinearPair c U z (p.2,p.1)‖) := hp.prod_symm
  apply hps.prod.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro j
  have h := nonlinearPair_sum_m c U z j (taylor_norm_summable_le (borelFold U j) ‖z‖ z le_rfl
        (borelFold_norm_summable U B R ‖z‖ hB hR (norm_nonneg _) hz hU j))
  rw [actual_borelFold_integral U B R hB hR hU j z hz] at h
  rw [←h]
  exact norm_tsum_le_tsum_norm (hps.prod_factor j)

/-- Actual normalized holomorphic Wiener germ satisfies the genuine full
straight-segment odd nonlinear Borel equation, with absolute summability of
all nonlinear integrals on a strictly positive disk. No analytic integral
identity is assumed; both the factorial beta integration and sum exchanges
are proved above. -/
theorem actual_holomorphic_germ_integral_equation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ T : ℝ, 0<T ∧ ∀ z : ℂ, T*‖z‖<1→
      Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold (actualWienerSeries c).sum j z else 0‖) ∧
      (sourceWienerSeries c).sum z=nonlinearAnalyticSource c (actualWienerSeries c).sum z ∧
      ∀ n : ℤ,(z^2-((n:ℂ)^2-1))*(actualWienerSeries c).sum z n=
        nonlinearAnalyticSource c (actualWienerSeries c).sum z n := by
  obtain ⟨B,R,hB,hR,hU⟩ := constructedBorel_geometric_bound c C q hC hq hc
  obtain ⟨S,hS,hSU,hSG⟩ := actual_source_common_radius c C q hC hq hc
  let T := max R (max S (2*q*B+1))
  have hRT : R≤T := le_max_left _ _
  have hST : S≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 0<T := by linarith
  have hsmall : q*B/T≤1/2 := by
    apply (div_le_iff₀ hT).mpr
    have hh : 2*q*B+1≤T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have he : ∀ m,fourierL1 (constructedBorel c m)≤B*T^m := fun m=>(hU m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hRT m) hB.le)
  refine ⟨T,hT,?_⟩
  intro z hz
  have hzS : S*‖z‖<1 := (mul_le_mul_of_nonneg_right hST (norm_nonneg _)).trans_lt hz
  have hzr : ‖z‖<1/S := (lt_div_iff₀ hS).mpr (by simpa [mul_comm] using hzS)
  have hb : ENNReal.ofReal ‖z‖<ENNReal.ofReal (1/S) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hzr
  have hUb : z∈EMetric.ball 0 (actualWienerSeries c).radius := by rw [EMetric.mem_ball,edist_dist,dist_zero_right];exact hb.trans_le hSU
  have hGb : z∈EMetric.ball 0 (sourceWienerSeries c).radius := by rw [EMetric.mem_ball,edist_dist,dist_zero_right];exact hb.trans_le hSG
  have hu : (actualWienerSeries c).sum=wienerTaylor (constructedBorel c) := funext (wienerSeries_sum_eq_taylor _)
  have hg : (sourceWienerSeries c).sum=wienerTaylor (borelSource c (constructedBorel c)) := funext (wienerSeries_sum_eq_taylor _)
  have hfull := full_nonlinear_borel_source_integral c (constructedBorel c) B T C q hB.le hT hC hq hsmall hc he z hz
  rw [←hu,←hg] at hfull
  have hs := nonlinear_analytic_source_norm_summable c (constructedBorel c) B T C q hB.le hT hC hq hsmall hc he z hz
  rw [←hu] at hs
  refine ⟨hs,hfull,?_⟩
  intro n
  rw [←hfull]
  exact actual_wiener_mode_equation c hc3 z n hUb hGb

end KGActual

#print axioms KGActual.actual_borelFold_integral
#print axioms KGActual.nonlinearPair_summable
#print axioms KGActual.full_nonlinear_borel_source_integral

#print axioms KGActual.nonlinear_analytic_source_norm_summable
#print axioms KGActual.actual_holomorphic_germ_integral_equation
