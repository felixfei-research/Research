import KleinGordonTransverseRayState

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

noncomputable def seedCoefficient (c : ℕ→ℂ) (a : ℝ) (m : ℕ) : HistorySpace a :=
  ⟨fun t=>((t:ℝ):ℂ)^m • toWiener (constructedBorel c m),by fun_prop⟩

noncomputable def seedHistorySeries (c : ℕ→ℂ) (a : ℝ) :
    FormalMultilinearSeries ℂ ℂ (HistorySpace a) := fun m=>ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (seedCoefficient c a m)

theorem seedHistorySeries_radius (c : ℕ→ℂ) (a R B : ℝ) (ha : 0<a) (hR : 0<R)
    (hB : 0≤B) (hc : ∀ m,fourierL1 (constructedBorel c m)≤B*R^m) :
    ENNReal.ofReal (1/(a*R))≤(seedHistorySeries c a).radius := by
  let r : ℝ≥0 := ⟨1/(a*R),by positivity⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : 0≤1/(a*R))]
  change (r:ℝ≥0∞)≤_
  apply FormalMultilinearSeries.le_radius_of_bound _ B
  intro m
  have hn : ‖seedCoefficient c a m‖≤a^m*(B*R^m) := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    change ‖((t:ℝ):ℂ)^m • toWiener (constructedBorel c m)‖≤_
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1,toWiener_norm]
    exact mul_le_mul (pow_le_pow_left₀ t.2.1 t.2.2 _) (hc m) (fourierL1_nonneg _) (by positivity)
  rw [seedHistorySeries,ContinuousMultilinearMap.norm_mkPiRing]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  change a^m*(B*R^m)*(1/(a*R))^m=B
  have h : a*R*(1/(a*R))=1 := by field_simp
  calc
    _ = B*(a*R*(1/(a*R)))^m := by simp only [mul_pow];ring
    _ = B := by rw [h,one_pow,mul_one]

noncomputable def analyticSeedHistory (c : ℕ→ℂ) (a : ℝ) (p : ℂ) : HistorySpace a :=
  p • (seedHistorySeries c a).sum p

theorem analyticSeedHistory_matches (c : ℕ→ℂ) (a : ℝ) (p : ℂ)
    (hp : p∈EMetric.ball 0 (seedHistorySeries c a).radius) (t : Icc 0 a) :
    analyticSeedHistory c a p t=p • (actualWienerSeries c).sum ((t:ℝ)*p) := by
  rw [analyticSeedHistory,ContinuousMap.smul_apply]
  congr 1
  change (ContinuousMap.evalCLM ℂ t) ((seedHistorySeries c a).sum p)=_
  unfold FormalMultilinearSeries.sum
  rw [(ContinuousMap.evalCLM ℂ t).map_tsum ((seedHistorySeries c a).summable hp)]
  apply tsum_congr
  intro m
  change ((seedHistorySeries c a m) (fun _=>p)) t=actualWienerSeries c m (fun _=>((t:ℝ):ℂ)*p)
  rw [seedHistorySeries,ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ContinuousMap.smul_apply,
    actualWienerSeries_monomial]
  change p^m • (((t:ℝ):ℂ)^m • toWiener (constructedBorel c m))=_
  rw [smul_smul,mul_pow,mul_comm]

/-- For every base nonreal direction, a common positive real seed segment
is a genuinely holomorphic map into the continuous-history Banach space.
For every nearby direction it is the normalized Borel germ and satisfies
the complete exact nonlinear real-ray equation. -/
theorem actual_transverse_seed (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p0 : ℂ) :
    ∃ a : ℝ, ∃ ha : 0<a, AnalyticAt ℂ (analyticSeedHistory c a) p0 ∧
      ∀ᶠ p in nhds p0,RayState (shiftedOddCoefficient c) p a (segmentCutoff a ha.le (analyticSeedHistory c a p)) ∧
        ∀ t : Icc 0 a, analyticSeedHistory c a p t=p • (actualWienerSeries c).sum ((t:ℝ)*p) := by
  obtain ⟨B,R,hB,hR,hcoeff⟩ := constructedBorel_geometric_bound c C q hC hq hc
  obtain ⟨T,hT,hEq⟩ := actual_holomorphic_germ_integral_equation c C q hc3 hC hq hc
  let Q := R+T
  have hQ : 0<Q := by dsimp [Q];positivity
  let a := 1/(2*Q*(‖p0‖+1)+1)
  have ha : 0<a := by dsimp [a];positivity
  have hsmall : Q*a*‖p0‖<1 := by
    dsimp [a]
    rw [show Q*(1/(2*Q*(‖p0‖+1)+1))*‖p0‖=Q*‖p0‖/(2*Q*(‖p0‖+1)+1) by ring]
    apply (div_lt_one (by positivity : 0<2*Q*(‖p0‖+1)+1)).2
    nlinarith [mul_nonneg hQ.le (norm_nonneg p0)]
  have hradius := seedHistorySeries_radius c a R B ha (by linarith) hB.le hcoeff
  have hmem : ∀ p : ℂ,Q*a*‖p‖<1→p∈EMetric.ball 0 (seedHistorySeries c a).radius := by
    intro p hp
    have hs : R*a*‖p‖<1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [Q];linarith : R≤Q) ha.le) (norm_nonneg p)).trans_lt hp
    have hn : ‖p‖<1/(a*R) := (lt_div_iff₀ (by positivity)).2 (by simpa [mul_comm,mul_left_comm,mul_assoc] using hs)
    have he := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<1/(a*R))).2 hn
    rw [EMetric.mem_ball,edist_dist,dist_zero_right]
    exact he.trans_le hradius
  have hpos : 0<(seedHistorySeries c a).radius :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0<1/(a*R))).trans_le hradius
  have hAna : AnalyticAt ℂ (analyticSeedHistory c a) p0 :=
    (analyticAt_id.smul (((seedHistorySeries c a).hasFPowerSeriesOnBall hpos).analyticOnNhd p0 (hmem p0 hsmall)))
  refine ⟨a,ha,hAna,?_⟩
  have hsmallnear : ∀ᶠ p in nhds p0,Q*a*‖p‖<1 := by
    change (fun p:ℂ=>Q*a*‖p‖) ⁻¹' Iio 1∈nhds p0
    exact (continuous_const.mul continuous_norm).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hsmall)
  filter_upwards [hsmallnear] with p hp
  let u := analyticSeedHistory c a p
  let g := segmentCutoff a ha.le u
  have he : ∀ t : Icc 0 a, u t=p • (actualWienerSeries c).sum ((t:ℝ)*p) := analyticSeedHistory_matches c a p (hmem p hp)
  have he' : ∀ t∈Icc 0 a, g t=p • (actualWienerSeries c).sum ((t:ℝ)*p) :=
    fun t ht=>(segmentCutoff_val a ha.le u ⟨t,ht⟩).trans (he ⟨t,ht⟩)
  have hgC := segmentCutoff_causal a ha.le u
  refine ⟨⟨segmentCutoff_BI a ha.le u,hgC,?_,?_,?_,?_⟩,he⟩
  · intro t ht
    rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_le_of_gt ht h.2)]
  · have hcont : Continuous (fun t=>u (clampInterval 0 a ha.le t)) :=
      u.continuous.comp (clampInterval_continuous 0 a ha.le)
    exact hcont.continuousOn.congr (fun s hs=>indicator_of_mem hs _)
  · intro t n hn
    change g t n=0
    by_cases ht : t∈Icc 0 a
    · rw [he' t ht,lp.coeFn_smul,Pi.smul_apply,actual_wiener_even_mode_zero c _ n (by omega),smul_zero]
    · change ((Icc 0 a).indicator (fun s=>u (clampInterval 0 a ha.le s)) t) n=0
      rw [indicator_of_notMem ht]
      rfl
  · intro t ht n
    change ((p*(t:ℂ))^2-((n:ℂ)^2-1))*g t n=rayNonlinear (shiftedOddCoefficient c) g t n
    have hTsmall : T*‖(t:ℂ)*p‖<1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,←mul_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (show T≤Q by dsimp [Q];linarith) ht.2 ht.1 hQ.le) (norm_nonneg _)).trans_lt ?_
      exact hp
    obtain ⟨hs,_,hmode⟩ := hEq ((t:ℂ)*p) hTsmall
    have hsrc := actual_ray_source_matches_complex c (actualWienerSeries c).sum p g a hgC he' t ht hs
    rw [he' t ht,hsrc,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply]
    change ((p*(t:ℂ))^2-((n:ℂ)^2-1))*(p*((actualWienerSeries c).sum ((t:ℂ)*p) n))=p*nonlinearAnalyticSource c (actualWienerSeries c).sum ((t:ℂ)*p) n
    rw [mul_comm p (t:ℂ),←mul_assoc,mul_comm _ p,mul_assoc,hmode n]

end KGActual
#print axioms KGActual.actual_transverse_seed
