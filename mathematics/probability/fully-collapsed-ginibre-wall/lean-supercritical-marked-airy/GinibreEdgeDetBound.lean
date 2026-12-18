import GinibreEdgeKernelLimit
import GinibreEdgeChartLaw

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

theorem edgeRawEval_uniformOn_compact (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (S : Set ℝ) (hS : IsCompact S) : ∃ M > 0, ∀ n v, v ∈ S → ‖edgeRawEval n v‖ ≤ M := by
  let g := fun v : ℝ => (K v v).re
  have hg : Continuous g := Complex.continuous_re.comp (H.continuousKernel.comp
    (continuous_id.prodMk continuous_id))
  obtain ⟨A,hA⟩ := (hS.image hg).bddAbove
  have hcomp : IsCompact (S ×ˢ S) := hS.prod hS
  have hUni : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => edgeProjectionKernel n p.1 p.2)
      (fun p => K p.1 p.2) atTop (S ×ˢ S) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcomp).mp
      H.localKernel.tendstoLocallyUniformlyOn
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hUni 1 zero_lt_one)
  have hb (n : ℕ) : ∃ B, ∀ v ∈ S, ‖edgeRawEval n v‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hS.image (edgeRawEval_continuous n).norm).bddAbove
    exact ⟨B,fun v hv => hB (mem_image_of_mem _ hv)⟩
  choose B hB using hb
  let M := 1+Real.sqrt (|A|+1)+ ∑ j ∈ Finset.range N, |B j|
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, |B j| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨M,by unfold M; linarith [Real.sqrt_nonneg (|A|+1)],?_⟩
  intro n v hv
  by_cases hn : N ≤ n
  · have h := hN n hn (v,v) ⟨hv,hv⟩
    have h1 : (edgeProjectionKernel n v v).re < A+1 := by
      have hh := Complex.abs_re_le_norm (K v v-edgeProjectionKernel n v v)
      rw [dist_eq_norm] at h
      have hb' := hA (mem_image_of_mem g hv)
      change (K v v).re ≤ A at hb'
      rw [Complex.sub_re] at hh
      linarith [neg_abs_le ((K v v).re-(edgeProjectionKernel n v v).re)]
    have hh : ‖edgeRawEval n v‖^2 ≤ |A|+1 := by
      rw [← @inner_self_eq_norm_sq ℂ BulkL2]
      change (⟪edgeRawEval n v,edgeRawEval n v⟫_ℂ).re ≤ _
      rw [edgeRawEval_inner]
      linarith [le_abs_self A]
    have hsmall : ‖edgeRawEval n v‖ ≤ Real.sqrt (|A|+1) := Real.le_sqrt (norm_nonneg _)
      (by positivity) |>.2 hh
    unfold M
    linarith
  · have htri : B n ≤ ∑ j ∈ Finset.range N, |B j| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_range.mpr (lt_of_not_ge hn)))
    exact (hB n v hv).trans (by unfold M; linarith [Real.sqrt_nonneg (|A|+1)])

lemma edgeKernel_real_diagonal_bound (n : ℕ) (a u v L M : ℝ) (ha : Real.sqrt 2 < a)
    (hu : |u| ≤ L) (hM : 0 < M) (hv : ‖edgeRawEval n v‖ ≤ M) :
    (edgeKernelFinite n a u v u v).re ≤ (bulkPositiveBound a 2)⁻¹*(M*Real.exp ((|a|+√2)*L))^2 := by
  let E := edgeTranslationStar n u (edgeRawEval n v)
  let T := edgeGram n a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hE := (edgeTranslationStar_bound n u (edgeRawEval n v)).trans
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  change ‖E‖ ≤ _ at hE
  have hInv := bulkCoercive_inverse_bound T c hc (edgeGram_coercive n a ha) E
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

theorem edgeKernelDet_bound (n k : ℕ) (a L M : ℝ) (ha : Real.sqrt 2 < a) (hM : 0 < M)
    (f : Fin k → ℝ × ℝ) (hu : ∀ i, |(f i).1| ≤ L) (hv : ∀ i, ‖edgeRawEval n (f i).2‖ ≤ M) :
    ‖(Matrix.of (fun i j => edgePhysicalK n a (f i) (f j))).det‖ ≤
      ((bulkPositiveBound a 2)⁻¹*(M*Real.exp ((|a|+√2)*L))^2)^k := by
  let Q := bulkKernelPairing n (Real.sqrt 2) a
  let z := fun i : Fin k => (Real.sqrt (edgeScale n) : ℂ) •
    bulkWeightedEval n (Real.sqrt 2) a (f i).1 (edgeScale n*(f i).2)
  have hGram : Matrix.of (fun i j => edgePhysicalK n a (f i) (f j)) = Q.gram z := by
    ext i j
    unfold edgePhysicalK
    rw [Matrix.of_apply,edgeKernel_actual_scaled n a _ _ _ _ ha,bulkKernelFinite_pairing]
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
  exact edgeKernel_real_diagonal_bound n a (f i).1 (f i).2 L M ha (hu i) hM (hv i)

#print axioms edgeKernelDet_bound
end
end GinibreWall
