import ASEPActualPalmMarkedCompletedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmRealLpOneIntegral {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:α→ℝ) (hf:MemLp f 1 μ):
    ‖hf.toLp f‖=∫a,|f a| ∂μ:=by
  rw [Lp.norm_def,eLpNorm_congr_ae hf.coeFn_toLp,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_one,inv_one,Real.rpow_one,Real.norm_eq_abs]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _)

theorem actualPalmL1PointwiseLimitAE {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F:ℕ→Ω→ℝ) (hF:∀n,MemLp (F n) 1 μ) (G:Ω→ℝ) (M:Lp ℝ 1 μ)
    (hL:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 M))
    (hAE:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (G a))):
    G=ᶠ[ae μ] (M:Ω→ℝ):=by
  haveI:Fact (1≤(1:ℝ≥0∞)):=⟨le_rfl⟩
  obtain ⟨r,hr,H⟩:=(tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hC:∀ᵐa∂μ,∀n,((hF n).toLp (F n)) a=F n a:=by
    rw [ae_all_iff];intro n;exact (hF n).coeFn_toLp
  filter_upwards [H,hC,hAE] with a ha hEq hT
  have H1:Tendsto (fun n=>F (r n) a) atTop (𝓝 (M a)):=ha.congr' (Eventually.of_forall fun n=>hEq (r n))
  exact tendsto_nhds_unique (hT.comp hr.tendsto_atTop) H1

theorem actualPalmL1SetIntegralLimit {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (B:Set Ω) (F:ℕ→Ω→ℝ) (hF:∀n,MemLp (F n) 1 μ) (G:Ω→ℝ) (hG:MemLp G 1 μ)
    (hL:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 (hG.toLp G))):
    Tendsto (fun n=>∫a in B,F n a ∂μ) atTop (𝓝 (∫a in B,G a ∂μ)):=by
  have hN:Tendsto (fun n=>‖(hF n).toLp (F n)-hG.toLp G‖) atTop (𝓝 0):=by
    simpa using (hL.sub (tendsto_const_nhds (x:=hG.toLp G))).norm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hN.eventually (eventually_lt_nhds hε)] with n hn
  rw [Real.dist_eq,←integral_sub ((memLp_one_iff_integrable.mp (hF n)).integrableOn) ((memLp_one_iff_integrable.mp hG).integrableOn)]
  have H:|∫a in B,F n a-G a ∂μ|≤∫a,|F n a-G a| ∂μ:=by
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_measure Measure.restrict_le_self
    · exact Eventually.of_forall fun a=>abs_nonneg _
    · exact ((memLp_one_iff_integrable.mp (hF n)).sub (memLp_one_iff_integrable.mp hG)).abs
  rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral] at hn
  exact H.trans_lt hn
#print axioms actualPalmRealLpOneIntegral
#print axioms actualPalmL1PointwiseLimitAE
#print axioms actualPalmL1SetIntegralLimit
end
end ASEPTwoPin
