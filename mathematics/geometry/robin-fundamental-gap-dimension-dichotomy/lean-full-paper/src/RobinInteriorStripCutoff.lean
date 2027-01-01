import RobinStripMomentWeak
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open FermionicReservoir
set_option maxHeartbeats 1500000
def stripCutoff (n:ℕ):ℝ→ℝ:=
  smoothIntervalTest (1/((n:ℝ)+4)) (1-1/((n:ℝ)+4)) n
theorem strip_cutoff_properties (n:ℕ):
    ContDiff ℝ ∞ (stripCutoff n) ∧ HasCompactSupport (stripCutoff n) ∧
    tsupport (stripCutoff n)⊆Ioo (0:ℝ) 1 ∧ (∀ x,0≤stripCutoff n x ∧ stripCutoff n x≤1):=by
  let δ:ℝ:=1/((n:ℝ)+4)
  have hδ:0<δ:=by positivity
  exact ⟨smoothIntervalTest_contDiff _ _ _,smoothIntervalTest_hasCompactSupport _ _ _,
    (smooth_interval_test_support _ _ _).trans (Icc_subset_Ioo hδ (by linarith)),
    fun x=>⟨smoothIntervalTest_nonneg _ _ _ _,smoothIntervalTest_le_one _ _ _ _⟩⟩
theorem strip_cutoff_eventually_one {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    ∀ᶠ n in atTop,stripCutoff n t=1 := by
  have hAt (c:ℝ):Tendsto (fun n:ℕ=>(n:ℝ)+c) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro A
    obtain ⟨N,hN⟩:=exists_nat_gt (A-c)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN':(N:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hδ:Tendsto (fun n:ℕ=>1/((n:ℝ)+4)) atTop (𝓝 0):=by
    simpa [one_div] using tendsto_inv_atTop_zero.comp (hAt 4)
  have hN1:∀ᶠ n:ℕ in atTop,2/t≤(n:ℝ)+1:=(hAt 1).eventually_ge_atTop _
  have hN2:∀ᶠ n:ℕ in atTop,2/(1-t)≤(n:ℝ)+1:=(hAt 1).eventually_ge_atTop _
  filter_upwards [hδ.eventually_lt_const (show 0<t/2 by linarith [ht.1]),hδ.eventually_lt_const (show 0<(1-t)/2 by linarith [ht.2]),hN1,hN2] with n h1 h2 h3 h4
  have h3':2≤((n:ℝ)+1)*t:=by have H:=(div_le_iff₀ ht.1).mp h3;simpa [mul_comm] using H
  have h4':2≤((n:ℝ)+1)*(1-t):=by have H:=(div_le_iff₀ (sub_pos.mpr ht.2)).mp h4;simpa [mul_comm] using H
  unfold stripCutoff smoothIntervalTest
  rw [Real.smoothTransition.one_of_one_le (by
    have H:=mul_le_mul_of_nonneg_left (show t/2≤t-1/((n:ℝ)+4) by linarith) (show 0≤(n:ℝ)+1 by positivity)
    nlinarith only [H,h3']),
    Real.smoothTransition.one_of_one_le (by
    have H:=mul_le_mul_of_nonneg_left (show (1-t)/2≤1-1/((n:ℝ)+4)-t by linarith) (show 0≤(n:ℝ)+1 by positivity)
    nlinarith only [H,h4']),one_mul]
theorem strip_cutoff_tendsto (t:ℝ):Tendsto (fun n=>stripCutoff n t) atTop (𝓝 ((Ioo (0:ℝ) 1).indicator (fun _=>1) t)):=by
  by_cases ht:t∈Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht]
    exact tendsto_const_nhds.congr' ((strip_cutoff_eventually_one ht).mono fun n hn=>hn.symm)
  · rw [indicator_of_notMem ht]
    exact tendsto_const_nhds.congr fun n=>(Function.notMem_support.mp (fun h=>ht ((strip_cutoff_properties n).2.2.1 (subset_tsupport _ h)))).symm
#print axioms strip_cutoff_properties
#print axioms strip_cutoff_eventually_one
#print axioms strip_cutoff_tendsto
end RobinFull
