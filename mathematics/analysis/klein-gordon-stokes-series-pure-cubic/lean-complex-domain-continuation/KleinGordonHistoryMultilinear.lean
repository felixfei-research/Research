import KleinGordonHistoryBanachProduct

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

/-- Continuous multilinear actual cutoff folds on the whole history Banach
space, allowing different inputs in every position. Degree n+2. -/
noncomputable def historyFoldML (a T : ℝ) (ha : 0≤a) (hT : 0≤T) :
    (n : ℕ)→ContinuousMultilinearMap ℂ (fun _ : Fin (n+2)=>HistorySpace a) (HistorySpace T)
  | 0 => ((ContinuousMultilinearMap.ofSubsingletonₗᵢ ℂ (HistorySpace a) (G':=HistorySpace T) (0:Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (historyProductCLM a a T ha ha hT)).uncurryLeft
  | n+1 =>
    ((((ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin (n+2)=>HistorySpace a) (HistorySpace T) (HistorySpace T)).flip)
      (historyFoldML a T ha hT n)).comp (historyProductCLM a T T ha hT hT)).uncurryLeft

theorem historyFoldML_zero (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (u : Fin 2→HistorySpace a) :
    historyFoldML a T ha hT 0 u=historyProduct a a T ha ha (u 0) (u 1) := by
  rfl

theorem historyFoldML_succ (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (n : ℕ) (u : Fin (n+3)→HistorySpace a) :
    historyFoldML a T ha hT (n+1) u=historyProduct a T T ha hT (u 0)
      (historyFoldML a T ha hT n (Fin.tail u)) := rfl

/-- True factorial norm bound for all distinct entries, not merely diagonal
evaluation. This makes the full nonlinear source an entire Banach-space
power series in the known history. -/
theorem historyFoldML_point_bound (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (n : ℕ) :
    ∀ (u : Fin (n+2)→HistorySpace a) (t : Icc 0 T),
      ‖historyFoldML a T ha hT n u t‖≤(∏ i,‖u i‖)*(t:ℝ)^(n+1)/((n+1).factorial:ℝ) := by
  induction n with
  | zero =>
    intro u t
    rw [historyFoldML_zero,historyProduct_apply,rayConv_interval _ _ (segmentCutoff_causal a ha _) (segmentCutoff_causal a ha _) t t.2.1]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
      (C:=‖u 0‖*‖u 1‖) (f:=fun s=>wienerConvolution (segmentCutoff a ha (u 0) s) (segmentCutoff a ha (u 1) ((t:ℝ)-s)))
      (fun s _=>(wienerConvolution_norm_le _ _).trans (mul_le_mul (segmentCutoff_bound a ha _ s)
        (segmentCutoff_bound a ha _ ((t:ℝ)-s)) (norm_nonneg _) (norm_nonneg _)))
    simpa [Fin.prod_univ_two,t.2.1,abs_of_nonneg t.2.1] using hi
  | succ n ih =>
    intro u t
    let w := historyFoldML a T ha hT n (Fin.tail u)
    let B : ℝ := ∏ i : Fin (n+2), ‖u i.succ‖
    have hB : 0≤B := Finset.prod_nonneg fun _ _=>norm_nonneg _
    rw [historyFoldML_succ,historyProduct_apply,rayConv_interval _ _ (segmentCutoff_causal a ha _) (segmentCutoff_causal T hT _) t t.2.1]
    change ‖∫ s in 0..(t:ℝ),wienerConvolution (segmentCutoff a ha (u 0) s) (segmentCutoff T hT w ((t:ℝ)-s))‖≤_
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
    have hi : Integrable (fun s=>wienerConvolution (segmentCutoff a ha (u 0) s) (segmentCutoff T hT w ((t:ℝ)-s))) :=
      boundedIntegrable_convolution_exists wienerConvolutionCLM (segmentCutoff_BI a ha _) (segmentCutoff_BI T hT _) t
    have hpoly : IntervalIntegrable (fun s : ℝ=>‖u 0‖*B*((t:ℝ)-s)^(n+1)/((n+1).factorial:ℝ)) volume 0 t := by
      apply Continuous.intervalIntegrable
      fun_prop
    calc
      _ ≤ ∫ s in 0..(t:ℝ),‖u 0‖*B*((t:ℝ)-s)^(n+1)/((n+1).factorial:ℝ) := by
        apply intervalIntegral.integral_mono_on t.2.1 hi.norm.intervalIntegrable hpoly
        intro s hs
        have hts : (t:ℝ)-s∈Icc 0 T := ⟨by linarith [hs.2],by linarith [hs.1,t.2.2]⟩
        have hw : ‖segmentCutoff T hT w ((t:ℝ)-s)‖ ≤ B*((t:ℝ)-s)^(n+1)/((n+1).factorial:ℝ) := by
          rw [show segmentCutoff T hT w ((t:ℝ)-s)=w ⟨(t:ℝ)-s,hts⟩ from segmentCutoff_val T hT w ⟨(t:ℝ)-s,hts⟩]
          exact ih (Fin.tail u) ⟨(t:ℝ)-s,hts⟩
        refine (wienerConvolution_norm_le _ _).trans ?_
        exact (mul_le_mul (segmentCutoff_bound a ha _ s) hw (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
      _ = _ := by
        have hcomp : (∫ s in 0..(t:ℝ),‖u 0‖*B*((t:ℝ)-s)^(n+1)/((n+1).factorial:ℝ)) =
            ∫ s in 0..(t:ℝ),‖u 0‖*B*s^(n+1)/((n+1).factorial:ℝ) := by
          simpa using (intervalIntegral.integral_comp_sub_left
            (a:=0) (b:=t) (fun s:ℝ=>‖u 0‖*B*s^(n+1)/((n+1).factorial:ℝ)) (t:ℝ))
        rw [hcomp,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
          zero_pow (by omega : n+1+1≠0),sub_zero,Fin.prod_univ_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        change ‖u 0‖*B*((t:ℝ)^(n+1+1)/((n:ℝ)+1+1))/((n+1:ℝ)*(n.factorial:ℝ))=‖u 0‖*B*(t:ℝ)^(n+1+1)/((n+1+1).factorial:ℝ)
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_div_assoc,div_div,←mul_div_assoc]

theorem historyFoldML_norm_bound (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (n : ℕ) :
    ‖historyFoldML a T ha hT n‖≤T^(n+1)/((n+1).factorial:ℝ) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  refine (historyFoldML_point_bound a T ha hT n u t).trans ?_
  calc
    _ ≤ (∏ i, ‖u i‖)*T^(n+1)/((n+1).factorial:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.2.1 t.2.2 _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Diagonal mixed history folds are exactly the actual causal Bochner
convolution folds on the requested finite segment, not a surrogate product. -/
theorem historyFoldML_matches_actual (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (u : HistorySpace a) (n : ℕ) :
    ∀ t : Icc 0 T, historyFoldML a T ha hT n (fun _=>u) t=rayFold (segmentCutoff a ha u) (n+2) t := by
  induction n with
  | zero => intro t;rw [historyFoldML_zero,historyProduct_apply];rfl
  | succ n ih =>
    intro t
    rw [historyFoldML_succ,historyProduct_apply]
    let f := segmentCutoff a ha u
    let w := historyFoldML a T ha hT n (fun _=>u)
    have hw : AgreeThrough (segmentCutoff T hT w) (rayFold f (n+2)) T := by
      intro s hs
      by_cases hneg : s<0
      · rw [segmentCutoff_causal T hT w s hneg,rayFold_causal f (segmentCutoff_causal a ha u) _ s hneg]
      · have hsm : s∈Icc 0 T := ⟨le_of_not_gt hneg,hs⟩
        rw [show segmentCutoff T hT w s=w ⟨s,hsm⟩ from segmentCutoff_val T hT w ⟨s,hsm⟩]
        exact ih ⟨s,hsm⟩
    exact rayConv_agreeThrough f (segmentCutoff T hT w) f (rayFold f (n+2)) T
      (segmentCutoff_causal a ha u) (segmentCutoff_causal T hT w) (segmentCutoff_causal a ha u)
      (rayFold_causal f (segmentCutoff_causal a ha u) _) (fun _ _=>rfl) hw t t.2.2

end KGActual
#print axioms KGActual.historyFoldML_norm_bound
#print axioms KGActual.historyFoldML_matches_actual
