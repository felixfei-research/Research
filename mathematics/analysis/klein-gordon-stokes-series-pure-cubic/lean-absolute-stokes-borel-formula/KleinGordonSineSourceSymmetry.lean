import KleinGordonSourceActualTaylor

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1400000

theorem zero_mem_firstOpenDomain : (0:ℂ)∈FirstOpenDomain := by
  right
  simp
  linarith [firstOddResonance_range.1]

theorem firstOpenDomain_preconnected : IsPreconnected FirstOpenDomain := by
  have h : StarConvex ℝ (0:ℂ) FirstOpenDomain := by
    intro y hy a b ha hb hab
    rw [smul_zero,zero_add,Complex.real_smul]
    exact firstOpenDomain_scale y hy b ⟨hb,by linarith⟩
  exact (h.isPathConnected zero_mem_firstOpenDomain).isConnected.isPreconnected

theorem actual_source_coeff_antisymmetric (c : ℕ→ℂ) (m : ℕ) (n : ℤ) :
    borelSource c (constructedBorel c) m (-n) = -borelSource c (constructedBorel c) m n := by
  have h := congrArg (fun p : Fourier=>p n) (borelSource_odd c _ (constructedBorel_odd c) m)
  change reflection (borelSource c (constructedBorel c) m) n = (-borelSource c (constructedBorel c) m) n at h
  rw [reflection_apply] at h
  exact h

theorem actual_source_coeff_even (c : ℕ→ℂ) (m : ℕ) (hm : ¬m%2=0) :
    borelSource c (constructedBorel c) m=0 :=
  taylorParity_borelSource c _ (constructedBorel_taylor_even c) m hm

theorem actual_source_series_antisymmetric (c : ℕ→ℂ) (z : ℂ) (n : ℤ) 
    (hz : z∈EMetric.ball 0 (sourceWienerSeries c).radius) :
    (sourceWienerSeries c).sum z (-n)= -(sourceWienerSeries c).sum z n := by
  have h1 := wienerSeries_mode_hasSum (borelSource c (constructedBorel c)) z (-n) hz
  have h2 := (wienerSeries_mode_hasSum (borelSource c (constructedBorel c)) z n hz).neg
  have he : (fun m=> -(z^m*borelSource c (constructedBorel c) m n)) =
      (fun m=>z^m*borelSource c (constructedBorel c) m (-n)) := by
    funext m
    rw [actual_source_coeff_antisymmetric,mul_neg]
  rw [he] at h2
  exact h1.unique h2

theorem actual_source_series_even (c : ℕ→ℂ) (z : ℂ) :
    (sourceWienerSeries c).sum (-z)=(sourceWienerSeries c).sum z := by
  change (wienerSeries (borelSource c (constructedBorel c))).sum (-z)=(wienerSeries (borelSource c (constructedBorel c))).sum z
  rw [wienerSeries_sum_eq_taylor,wienerSeries_sum_eq_taylor]
  unfold wienerTaylor
  apply tsum_congr
  intro m
  by_cases hm : m%2=0
  · have he : Even m := ⟨m/2,by omega⟩
    rw [he.neg_pow]
  · rw [actual_source_coeff_even c m hm,toWiener_zero,smul_zero,smul_zero]

/-- Exact sine-reflection and complex argument parity of the full actual
nonlinear source, extended from its normalized Fourier germ by holomorphic uniqueness. -/
theorem actual_source_sine_and_even (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    ∀ z∈FirstOpenDomain, (∀ n:ℤ,G z (-n) = -G z n) ∧ G (-z)=G z := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  have hGa := actual_source_analytic_on_domain c C q hc3 hC hq hc
  have hGerm := actual_source_germ_overlap c C q hc3 hC hq hc
  obtain ⟨R,hR,_,hGr⟩ := actual_source_common_radius c C q hC hq hc
  have hRad : ∀ᶠ z : ℂ in nhds 0,z∈EMetric.ball 0 (sourceWienerSeries c).radius := by
    apply EMetric.ball_mem_nhds
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0<1/R)) hGr
  change ∀ z∈FirstOpenDomain,(∀ n:ℤ,G z (-n)= -G z n) ∧ G (-z)=G z
  intro z hz
  constructor
  · intro n
    let f : ℂ→ℂ := fun w=>G w (-n)
    let g : ℂ→ℂ := fun w=> -G w n
    have hf : AnalyticOnNhd ℂ f FirstOpenDomain := fun p hp=>
      AnalyticAt.comp (g:=fun v:Wiener=>v (-n)) (f:=G) (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (wienerCoordinate (-n)) (G p)) (hGa p hp)
    have hg : AnalyticOnNhd ℂ g FirstOpenDomain := fun p hp=>
      (AnalyticAt.comp (g:=fun v:Wiener=>v n) (f:=G) (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (wienerCoordinate n) (G p)) (hGa p hp)).neg
    have he : f=ᶠ[nhds 0] g := by
      filter_upwards [hRad,hGerm] with w hw heq
      change G w (-n) = -G w n
      change G w = _ at heq
      rw [heq]
      exact actual_source_series_antisymmetric c w n hw
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg firstOpenDomain_preconnected zero_mem_firstOpenDomain he hz
  · let f : ℂ→Wiener := fun w=>G (-w)
    have hf : AnalyticOnNhd ℂ f FirstOpenDomain := by
      intro w hw
      have hm : -w∈FirstOpenDomain := by
        rcases hw with h|h
        · left;simpa only [Complex.neg_im,neg_ne_zero] using h
        · right;simpa only [norm_neg] using h
      exact (hGa (-w) hm).comp analyticAt_id.neg
    have heNeg : ∀ᶠ w : ℂ in nhds 0,G (-w)=(sourceWienerSeries c).sum (-w) := by
      have hNeg : Tendsto (fun w:ℂ=> -w) (nhds 0) (nhds 0) := by
        simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
      exact hNeg.eventually hGerm
    have he : f=ᶠ[nhds 0] G := by
      filter_upwards [hGerm,heNeg] with w hw hwneg
      change G (-w)=G w
      change G w=_ at hw
      rw [hw,hwneg,actual_source_series_even]
    exact hf.eqOn_of_preconnected_of_eventuallyEq hGa firstOpenDomain_preconnected zero_mem_firstOpenDomain he hz

end KGActual
#print axioms KGActual.actual_source_sine_and_even
