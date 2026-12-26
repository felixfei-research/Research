import KleinGordonHistoryMultilinear

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

/-- Entire history power series of degrees at least two with coefficient d(n)
in degree n+2. Its genuine multilinear coefficients are the actual
causal convolution folds. -/
noncomputable def historySeries (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (d : ℕ→ℂ) :
    FormalMultilinearSeries ℂ (HistorySpace a) (HistorySpace T)
  | 0=>0
  | 1=>0
  | n+2=>d n • historyFoldML a T ha hT n

theorem historySeries_radius_top (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (d : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hd : ∀ n, ‖d n‖≤L^(n+1)) :
    (historySeries a T ha hT d).radius=⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  apply (summable_nat_add_iff 2).1
  have hs := (Real.summable_pow_div_factorial (L*T*(r:ℝ))).mul_left (L*T*(r:ℝ)^2)
  apply hs.of_nonneg_of_le (fun _=>by positivity)
  intro n
  change ‖d n • historyFoldML a T ha hT n‖*(r:ℝ)^(n+2)≤_
  have hL0 : 0≤L := by linarith
  have hfac : (n.factorial:ℝ)≤((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (show n≤n+1 by omega)
  have hfpos : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hnorm : ‖d n • historyFoldML a T ha hT n‖≤‖d n‖*(T^(n+1)/((n+1).factorial:ℝ)) := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    change ‖d n • historyFoldML a T ha hT n m‖≤_
    rw [norm_smul]
    have hfold := (ContinuousMultilinearMap.le_opNorm (historyFoldML a T ha hT n) m).trans
      (mul_le_mul_of_nonneg_right (historyFoldML_norm_bound a T ha hT n) (by positivity))
    exact (mul_le_mul_of_nonneg_left hfold (norm_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ (‖d n‖*(T^(n+1)/((n+1).factorial:ℝ)))*(r:ℝ)^(n+2) := mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ ≤ (L^(n+1)*(T^(n+1)/((n+1).factorial:ℝ)))*(r:ℝ)^(n+2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd n) (by positivity)) (by positivity)
    _ ≤ (L^(n+1)*(T^(n+1)/(n.factorial:ℝ)))*(r:ℝ)^(n+2) := by
      gcongr
    _ = _ := by simp only [pow_add,mul_pow];ring

/-- The actual nonlinear history series is entire as a map of the full
continuous history Banach space, not just individual Fourier coordinates
or real parameter values. -/
theorem historySeries_entire (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (d : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hd : ∀ n, ‖d n‖≤L^(n+1)) (u : HistorySpace a) :
    AnalyticAt ℂ (historySeries a T ha hT d).sum u := by
  have hr := historySeries_radius_top a T ha hT d L hL hd
  have h : 0<(historySeries a T ha hT d).radius := by rw [hr];exact ENNReal.zero_lt_top
  apply ((historySeries a T ha hT d).hasFPowerSeriesOnBall h).analyticOnNhd
  rw [hr,EMetric.mem_ball]
  exact lt_top_iff_ne_top.mpr (edist_ne_top _ _)

theorem historySeries_matches_actual (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (d : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hd : ∀ n, ‖d n‖≤L^(n+1)) (u : HistorySpace a) (t : Icc 0 T) :
    (historySeries a T ha hT d).sum u t =
      ∑' n,d n • rayFold (segmentCutoff a ha u) (n+2) t := by
  let P := historySeries a T ha hT d
  have hr := historySeries_radius_top a T ha hT d L hL hd
  have hu : u∈EMetric.ball 0 P.radius := by
    change u∈EMetric.ball 0 (historySeries a T ha hT d).radius
    rw [hr,EMetric.mem_ball]
    exact lt_top_iff_ne_top.mpr (edist_ne_top _ _)
  have hs : Summable (fun n=>P n (fun _=>u)) := P.summable hu
  have hzero : ∑ n∈Finset.range 2,P n (fun _=>u)=0 := by
    simp [P,historySeries,Finset.sum_range_succ]
  have hshift : (∑' n,P (n+2) (fun _=>u))=P.sum u := by
    simpa only [hzero,zero_add,FormalMultilinearSeries.sum] using hs.sum_add_tsum_nat_add 2
  change (ContinuousMap.evalCLM ℂ t) (P.sum u)=_
  rw [←hshift]
  have hs3 : Summable (fun n=>P (n+2) (fun _=>u)) := (summable_nat_add_iff 2).2 hs
  rw [(ContinuousMap.evalCLM ℂ t).map_tsum hs3]
  apply tsum_congr
  intro n
  change (d n • historyFoldML a T ha hT n (fun _=>u)) t=_
  rw [ContinuousMap.smul_apply,historyFoldML_matches_actual]

end KGActual

#print axioms KGActual.historySeries_radius_top
#print axioms KGActual.historySeries_entire
#print axioms KGActual.historySeries_matches_actual
