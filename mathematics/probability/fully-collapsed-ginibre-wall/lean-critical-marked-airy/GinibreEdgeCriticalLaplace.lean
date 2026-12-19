import GinibreEdgeCriticalKernel
import GinibreEdgeMarks

open NormedSpace MeasureTheory Filter Set Real Complex Matrix
open scoped ENNReal Topology Real Matrix ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 4000000

lemma edgeCritical_kernel_diagonal_bound(n : ℕ) (a u v L M : ℝ)
    (hu : |u| ≤ L) (hM : 0 < M) (hv : ‖edgeRawEval n v‖ ≤ M) :
    (edgeKernelFinite n a u v u v).re ≤ (bulkPositiveBound a 2)⁻¹*(M*Real.exp ((|a|+√2)*L))^2 := by
  let E := edgeTranslationStar n u (edgeRawEval n v)
  let T := edgeGram n a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hE := (edgeTranslationStar_bound n u (edgeRawEval n v)).trans
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  change ‖E‖ ≤ _ at hE
  have hInv := bulkCoercive_inverse_bound T c hc (edgeGram_coercive_all n a) E
  have hRe := (Complex.re_le_norm ⟪E,Ring.inverse T E⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hEF : bulkFactor n a u * ‖E‖ ≤ M * Real.exp ((|a|+√2)*L) := by
    unfold bulkFactor
    refine (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add, mul_comm _ M]
    gcongr
    have hu' : -a*u ≤ |a| *|u| := by calc
      -a*u ≤ |(-a)*u| := le_abs_self _
      _ = _ := by rw [abs_mul,abs_neg]
    have hs := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |a|+√2)
    have hx : 0 ≤ u^2/(2*bulkN n) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (bulkN_pos n).le)
    nlinarith
  change (((bulkFactor n a u * bulkFactor n a u : ℝ):ℂ) * ⟪E,Ring.inverse T E⟫_ℂ).re ≤ _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hF : 0 ≤ bulkFactor n a u := Real.exp_pos _ |>.le
  calc
    _ ≤ (bulkFactor n a u)^2 * (‖E‖*(c⁻¹*‖E‖)) := by
      rw [pow_two]
      gcongr
      exact hRe.trans (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))
    _ = c⁻¹*(bulkFactor n a u * ‖E‖)^2 := by ring
    _ ≤ _ := by
      gcongr

theorem edgeCritical_kernelDet_bound (n k : ℕ) (a L M : ℝ) (hM : 0 < M)
    (f : Fin k → ℝ × ℝ) (hu : ∀ i, |(f i).1| ≤ L) (hv : ∀ i, ‖edgeRawEval n (f i).2‖ ≤ M) :
    ‖(Matrix.of (fun i j => edgePhysicalK n a (f i) (f j))).det‖ ≤
      ((bulkPositiveBound a 2)⁻¹*(M*Real.exp ((|a|+√2)*L))^2)^k := by
  let Q := bulkKernelPairing n (Real.sqrt 2) a
  let z := fun i : Fin k => (Real.sqrt (edgeScale n) : ℂ) •
    bulkWeightedEval n (Real.sqrt 2) a (f i).1 (edgeScale n*(f i).2)
  have hGram : Matrix.of (fun i j => edgePhysicalK n a (f i) (f j)) = Q.gram z := by
    ext i j
    unfold edgePhysicalK
    rw [Matrix.of_apply,edgeCritical_kernel_actual_scaled n a _ _ _ _,bulkKernelFinite_pairing]
    change _ = Q.pair (z i) (z j)
    unfold z
    rw [PositivePairing.smul_left,Q.smul_right,Complex.star_def,Complex.conj_ofReal,← mul_assoc]
    have hS : (Real.sqrt (edgeScale n):ℂ)*(Real.sqrt (edgeScale n):ℂ) = (edgeScale n:ℂ) := by
      exact_mod_cast (show √(edgeScale n)*√(edgeScale n) = edgeScale n by
        rw [← sq,Real.sq_sqrt (edgeScale_pos n).le])
    rw [hS]
  rw [hGram]
  refine (bulkGramHadamard Q k z).trans ?_
  let C := (bulkPositiveBound a 2)⁻¹*(M*Real.exp ((|a|+√2)*L))^2
  change (∏ i, (Q.pair (z i) (z i)).re) ≤ C^k
  rw [← show (∏ _i : Fin k, C) = C^k from by simp]
  apply Finset.prod_le_prod (fun i _ => Q.diagonal_nonneg (z i))
  intro i _
  have e := congrArg (fun A : Matrix (Fin k) (Fin k) ℂ => (A i i).re) hGram
  change (edgePhysicalK n a (f i) (f i)).re = (Q.pair (z i) (z i)).re at e
  rw [← e]
  exact edgeCritical_kernel_diagonal_bound n a (f i).1 (f i).2 L M (hu i) hM (hv i)

theorem edgeCritical_actual_Fredholm_finite(n : ℕ) (a : ℝ)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) :
    edgeOfficialLaplace n a h = bulkFredholmSeries bulkHalfPlane h (edgePhysicalK n a) := by
  unfold edgeOfficialLaplace
  rw [← bulk_actual_conditioned_chart_identity,bulk_finite_Laplace_is_conditional_chart,
    bulk_actual_finite_Laplace_series _ _ _ _ (hm.comp (edgeChartEquiv n).measurable) (fun _ => hb _)]
  unfold bulkFredholmSeries
  congr 1
  funext k
  unfold bulkFredholmTerm bulkPlainWeightedMoment
  congr 1
  let M := edgeChartProductEquiv n k
  let F : (Fin k → ℝ × ℝ) → ℂ := fun x => (∏ i, h (x i)) *
    bulkCorrDet (bulkPhysicalK n (Real.sqrt 2) a) k (M.symm x)
  have hF (x : Fin k → ℝ × ℝ) : (∏ i, ((h ∘ edgeChartEquiv n) (x i))) *
      bulkCorrDet (bulkPhysicalK n (Real.sqrt 2) a) k x = F (M x) := by
    unfold F
    rw [M.symm_apply_apply]
    rfl
  simp_rw [hF]
  rw [← integral_map_equiv M,edgeChart_map_product,integral_smul_measure]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (edgeScale_pos n).le]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold F
  have hk : bulkCorrDet (edgePhysicalK n a) k x =
      ((edgeScale n : ℝ):ℂ)^k * bulkCorrDet (bulkPhysicalK n (Real.sqrt 2) a) k (M.symm x) := by
    unfold bulkCorrDet edgePhysicalK bulkPhysicalK
    simp_rw [edgeCritical_kernel_actual_scaled n a _ _ _ _]
    change (((edgeScale n : ℝ):ℂ) • (Matrix.of (fun i j : Fin k =>
      bulkKernelFinite n (Real.sqrt 2) a (M.symm x i).1 (M.symm x i).2
        (M.symm x j).1 (M.symm x j).2))).det = _
    rw [Matrix.det_smul,Fintype.card_fin]
  change _ = (∏ i,h (x i))*bulkCorrDet (edgePhysicalK n a) k x
  rw [hk,Complex.real_smul,Complex.ofReal_pow]
  ring

lemma edgeCritical_kernelFinite_continuous(n : ℕ) (a : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => edgePhysicalK n a q.1 q.2) := by
  have h : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((q.1.1, edgeScale n * q.1.2),(q.2.1,edgeScale n * q.2.2))) := by fun_prop
  unfold edgePhysicalK
  simp_rw [edgeCritical_kernel_actual_scaled n a _ _ _ _]
  exact continuous_const.mul ((bulkFiniteKernel_continuous n (Real.sqrt 2) a).comp h)

lemma edgeCritical_kernelDet_pointwise (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (hcut : EdgeCriticalDenseness P) (k : ℕ) (f : Fin k → ℝ × ℝ) :
    Tendsto (fun n => (Matrix.of (fun i j => edgePhysicalK n (Real.sqrt 2) (f i) (f j))).det)
      atTop (𝓝 ((Matrix.of (fun i j => edgeMarkedKernel K (Real.sqrt 2) (f i).1 (f i).2 (f j).1 (f j).2)).det)) := by
  apply ((continuous_id.matrix_det).tendsto _).comp
  exact tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => edgeCritical_actual_marked_kernel_pointwise
    P K H hcut (f i).1 (f i).2 (f j).1 (f j).2))

theorem edgeCritical_actual_Fredholm_series (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (test : ℝ × ℝ → ℂ)
    (ht : Measurable test) (htb : ∀ x, ‖test x‖ ≤ 1) (P : BulkEnd) (K : ℝ → ℝ → ℂ)
    (H : EdgeHermiteInput P K) (hcut : EdgeCriticalDenseness P) (L : ℝ) (V : Set ℝ) (hV : IsCompact V)
    (hμ : ∀ᵐ x ∂μ, |x.1| ≤ L ∧ x.2 ∈ V) :
    Tendsto (fun n => bulkFredholmSeries μ test (edgePhysicalK n (Real.sqrt 2)))
      atTop (𝓝 (bulkFredholmSeries μ test (fun x y => edgeMarkedKernel K (Real.sqrt 2) x.1 x.2 y.1 y.2))) := by
  obtain ⟨M,hM,hMv⟩ := edgeRawEval_uniformOn_compact P K H V hV
  let D := (bulkPositiveBound (Real.sqrt 2) 2)⁻¹*(M*Real.exp ((|Real.sqrt 2|+√2)*L))^2
  let m := μ.real univ
  let W := fun k : ℕ => (D*m)^k/(k.factorial:ℝ)
  let F := fun k n (f : Fin k → ℝ × ℝ) =>
    (∏ i, test (f i)) * (Matrix.of (fun i j => edgePhysicalK n (Real.sqrt 2) (f i) (f j))).det
  let G := fun k (f : Fin k → ℝ × ℝ) =>
    (∏ i, test (f i)) * (Matrix.of (fun i j => edgeMarkedKernel K (Real.sqrt 2) (f i).1 (f i).2 (f j).1 (f j).2)).det
  let μprod := fun k : ℕ => Measure.pi (fun _ : Fin k => μ)
  have hF : ∀ k n, Measurable (F k n) := by
    intro k n
    unfold F
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun i _ => ht.comp (measurable_pi_apply i))
    · simp only [Matrix.det_apply', Matrix.of_apply]
      apply Finset.measurable_sum
      intro σ _
      apply Measurable.const_mul
      apply Finset.measurable_prod
      intro i _
      have hσ : Measurable (fun f : Fin k → ℝ × ℝ => f (σ i)) := measurable_pi_apply (σ i)
      have hi : Measurable (fun f : Fin k → ℝ × ℝ => f i) := measurable_pi_apply i
      have hp : Measurable (fun f : Fin k → ℝ × ℝ => (f (σ i),f i)) := hσ.prodMk hi
      have hme : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        edgePhysicalK n (Real.sqrt 2) q.1 q.2) := (edgeCritical_kernelFinite_continuous n (Real.sqrt 2)).measurable
      intro S hS
      have hh := hp (hme hS)
      exact hh

  have hconv : ∀ k f, Tendsto (fun n => F k n f) atTop (𝓝 (G k f)) :=
    fun k f => (edgeCritical_kernelDet_pointwise P K H hcut k f).const_mul _
  have hbox (k : ℕ) : ∀ᵐ f ∂μprod k, ∀ i, |(f i).1| ≤ L ∧ (f i).2 ∈ V := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae hμ
  have hb (k n : ℕ) : ∀ᵐ f ∂μprod k, ‖F k n f‖ ≤ D^k := by
    filter_upwards [hbox k] with f hf
    have hdet := edgeCritical_kernelDet_bound n k (Real.sqrt 2) L M hM f (fun i => (hf i).1) (fun i => hMv n (f i).2 (hf i).2)
    have ht₁ : ‖∏ i, test (f i)‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => htb _)
    unfold F
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ht₁ (norm_nonneg _)).trans (by simpa only [one_mul] using hdet)
  have hI (k : ℕ) : Integrable (fun _ : Fin k → ℝ × ℝ => D^k) (μprod k) := integrable_const _
  have hw : Summable W := (NormedSpace.expSeries_div_hasSum_exp ℝ (D*m)).summable
  unfold bulkFredholmSeries
  apply tendsto_tsum_of_dominated_convergence hw
  · intro k
    have hInt : Tendsto (fun n => ∫ f, F k n f ∂μprod k) atTop (𝓝 (∫ f, G k f ∂μprod k)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => D^k)
      · exact fun n => (hF k n).aestronglyMeasurable
      · exact hI k
      · exact hb k
      · exact Eventually.of_forall (hconv k)
    exact hInt.const_mul (k.factorial:ℂ)⁻¹
  · filter_upwards [] with n k
    change ‖(k.factorial:ℂ)⁻¹*(∫ f, F k n f ∂μprod k)‖ ≤ W k
    have hbound := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((hI k).mono' (hF k n).aestronglyMeasurable (hb k n)).norm (hI k) (hb k n))
    have hmass : (μprod k).real univ = m^k := by
      simp [μprod,Measure.real,Measure.pi_univ,m,ENNReal.toReal_pow]
    rw [integral_const,hmass,smul_eq_mul] at hbound
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    unfold W
    rw [mul_pow,div_eq_inv_mul,mul_comm (D^k)]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

theorem edgeCritical_actual_compact_Laplace(P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (hcut : EdgeCriticalDenseness P) (L : ℝ) (V : Set ℝ) (hV : IsCompact V)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L ∧ x.2 ∈ V) (hsupp : ∀ x ∉ S, h x = 0) :
    Tendsto (fun n => edgeOfficialLaplace n (Real.sqrt 2) h) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) h
        (fun x y => edgeMarkedKernel K (Real.sqrt 2) x.1 x.2 y.1 y.2))) := by
  let μ := bulkHalfPlane.restrict S
  letI : IsFiniteMeasure μ := ⟨by simpa [μ,hS] using hfin⟩
  have hμ : ∀ᵐ x ∂μ, |x.1| ≤ L ∧ x.2 ∈ V := (ae_restrict_mem hS).mono hcoord
  have h1 (n : ℕ) : edgeOfficialLaplace n (Real.sqrt 2) h = bulkFredholmSeries μ h (edgePhysicalK n (Real.sqrt 2)) := by
    rw [edgeCritical_actual_Fredholm_finite n (Real.sqrt 2) h hm hb]
    unfold bulkFredholmSeries
    congr 1
    funext k
    unfold bulkFredholmTerm μ
    exact congrArg ((k.factorial : ℂ)⁻¹ * ·) (edge_series_support_restrict n k (Real.sqrt 2) h S hS hsupp)
  simp_rw [h1]
  exact edgeCritical_actual_Fredholm_series μ h hm hb P K H hcut L V hV hμ

theorem edgeCritical_actual_ginibre_marked_Airy_compact_Laplace(P : BulkEnd) (Ai : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai))
    (hcut : EdgeCriticalDenseness P) (L : ℝ) (V : Set ℝ) (hV : IsCompact V)
    (f : ℝ × ℝ → ℝ) (hm : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L ∧ x.2 ∈ V) (hsupp : ∀ x ∉ S, f x = 0) :
    Tendsto (fun n => edgeActualMicroscopicLaplace n (Real.sqrt 2) f) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) (bulkPhysicalLaplaceWeight f)
        (fun x y => edgeMarkedKernel (edgeAiryReference Ai) (Real.sqrt 2) x.1 x.2 y.1 y.2))) := by
  have hme : Measurable (bulkPhysicalLaplaceWeight f) := by unfold bulkPhysicalLaplaceWeight; fun_prop
  have hnorm (x : ℝ × ℝ) : ‖bulkPhysicalLaplaceWeight f x‖ ≤ 1 := by
    unfold bulkPhysicalLaplaceWeight
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (hpos x))))]
    linarith [Real.exp_pos (-f x)]
  have hs (x : ℝ × ℝ) (hx : x ∉ S) : bulkPhysicalLaplaceWeight f x = 0 := by
    simp [bulkPhysicalLaplaceWeight,hsupp x hx]
  have h := edgeCritical_actual_compact_Laplace P (edgeAiryReference Ai) H hcut L V hV _ hme hnorm S hS hfin hcoord hs
  have he (n : ℕ) : edgeOfficialLaplace n (Real.sqrt 2) (bulkPhysicalLaplaceWeight f) =
      edgeActualMicroscopicLaplace n (Real.sqrt 2) f := by
    unfold edgeOfficialLaplace bulkOfficialConditionedLaPlace edgeActualMicroscopicLaplace
    simp_rw [Function.comp_def,edge_actual_physical_coordinates]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    simp only [bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,← add_sub_assoc,add_sub_cancel_left]
    rw [← Complex.ofReal_prod,← Real.exp_sum, Finset.sum_neg_distrib]
  simpa only [he] using h

theorem edgeCritical_actual_independent_marks_factor (Ai : ℝ → ℝ) (k : ℕ)
    (f : Fin k → ℝ × ℝ) :
    (Matrix.of (fun i j => edgeMarkedKernel (edgeAiryReference Ai) (√2)
      (f i).1 (f i).2 (f j).1 (f j).2)).det =
      (∏ i, ((2*√2*Real.exp (-2*√2*(f i).1):ℝ):ℂ)) *
        (Matrix.of (fun i j => edgeAiryReference Ai (f i).2 (f j).2)).det :=
  edge_limiting_marks_factor (edgeAiryReference Ai) (√2) k f

theorem edgeCritical_mark_density_mass :
    ∫ u in Ioi (0:ℝ), 2*√2*Real.exp (-2*√2*u) = 1 := by
  have h : 0 < 2*√(2:ℝ) := by positivity
  rw [integral_const_mul,integral_exp_mul_Ioi (a := -2*√2) (by linarith) 0]
  simp only [mul_zero,Real.exp_zero,neg_div,neg_neg]
  field_simp [h.ne']

#print axioms edgeCritical_actual_independent_marks_factor
#print axioms edgeCritical_mark_density_mass
#print axioms edgeCritical_actual_ginibre_marked_Airy_compact_Laplace
end
end GinibreWall
