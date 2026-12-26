import LondonActualPointNeutralDefectComparison
import LondonActualHalfCoulombPairIntegrable
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[SigmaFinite ν]

/-- A moving Coulomb center measurable in spectator coordinates has
an absolutely integrable quadratic form for any bounded wave with
compact coordinate support and finite spectator support. No bound on
the position of the moving center is needed. Coincident coordinates
are a null set even for center functions varying with spectators. -/
theorem actual_london_compact_moving_coulomb (hDim:Module.finrank ℝ E=3)
    (c:Y→E)(hc:Measurable c)(F:E×Y→ℝ)(hF:Measurable F)
    {B R:ℝ}(hB:0≤B)(hR:0≤R)(hFB:∀q,|F q|≤B)
    (K:Set Y)(hK:MeasurableSet K)(hKfinite:ν K<⊤)
    (hFT:∀x z,R≤‖x‖→F (x,z)=0)(hFZ:∀x z,z∉K→F (x,z)=0):
    Integrable (fun q:E×Y=>londonCoulombKernel q.1 (c q.2)*(F q)^2) (μ.prod ν) ∧
    (∀ᵐq:E×Y ∂μ.prod ν,q.1≠c q.2):=by
  let C:=closedBall (0:E) R
  let A:=C.indicator (fun _ : E=>(1:ℝ))
  let W:=(closedBall (0:E) 1).indicator (fun x:E=>‖x‖⁻¹)
  let Z:=K.indicator (fun _ : Y=>(1:ℝ))
  let V:=fun q:E×Y=>londonCoulombKernel q.1 (c q.2)*(F q)^2
  have hAi:Integrable A μ:=(integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hZi:Integrable Z ν:=(integrable_indicator_iff hK).2 (integrableOn_const hKfinite.ne (by simp))
  have hWi:Integrable W μ:=by
    have H:=actual_london_coulomb_ball_integrable μ hDim 1
    have HE:londonCoulombKernel (0:E)=(fun x:E=>‖x‖⁻¹):=by funext x;simp [londonCoulombKernel]
    rw [HE] at H
    exact H
  have hVM:Measurable V:=by unfold V londonCoulombKernel;fun_prop
  have hW0(x:E):0≤W x:=by by_cases hx:x∈closedBall (0:E) 1 <;> simp [W,hx] <;> positivity
  have hA0(x:E):0≤A x:=by by_cases hx:x∈C <;> simp [A,hx]
  have hZ0(z:Y):0≤Z z:=by by_cases hz:z∈K <;> simp [Z,hz]
  have hTri(x:E)(z:Y):‖V (x,z)‖≤(B^2*Z z)*(A x+W (x-c z)):=by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold V londonCoulombKernel;positivity)]
    by_cases hz:z∈K
    · by_cases hx:x∈C
      · have hOne:A x=1:=indicator_of_mem hx _
        have hZ:Z z=1:=indicator_of_mem hz _
        have hF2:(F (x,z))^2≤B^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFB (x,z)) 2
        have hKernel:londonCoulombKernel x (c z)≤1+W (x-c z):=by
          by_cases hn:x-c z∈closedBall (0:E) 1
          · simp [W,hn,londonCoulombKernel]
          · have hN:1<‖x-c z‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using hn
            unfold londonCoulombKernel
            rw [show W (x-c z)=0 from indicator_of_notMem hn _,add_zero]
            exact (inv_le_one₀ (zero_lt_one.trans hN)).2 hN.le
        rw [hOne,hZ,mul_one]
        unfold V
        exact (mul_le_mul hKernel hF2 (sq_nonneg _) (add_nonneg zero_le_one (hW0 _))).trans_eq (mul_comm _ _)
      · have hN:R≤‖x‖:=le_of_lt (by simpa [C,mem_closedBall,dist_zero_right,not_le] using hx)
        simp only [V,hFT x z hN,zero_pow (by norm_num:2≠0),mul_zero]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (hZ0 _)) (add_nonneg (hA0 _) (hW0 _))
    · simp only [V,hFZ x z hz,zero_pow (by norm_num:2≠0),mul_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (hZ0 _)) (add_nonneg (hA0 _) (hW0 _))
  have hTr(z:Y):Integrable (fun x:E=>W (x-c z)) μ:=by
    have H:Integrable (fun x:E=>W (-c z+x)) μ:=(measurePreserving_add_left μ (-c z)).integrable_comp_of_integrable hWi
    simpa only [sub_eq_add_neg,add_comm] using H
  have hRow(z:Y):Integrable (fun x:E=>V (x,z)) μ:=by
    exact ((hAi.add (hTr z)).const_mul (B^2*Z z)).mono' (hVM.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun x=>hTri x z))
  have hOuter:Integrable (fun z:Y=>∫x:E,‖V (x,z)‖ ∂μ) ν:=by
    apply (hZi.const_mul (B^2*((∫x:E,A x ∂μ)+(∫x:E,W x ∂μ)))).mono' (hVM.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    filter_upwards [] with z
    have hPos:0≤∫x:E,‖V (x,z)‖ ∂μ:=integral_nonneg (fun _=>norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hPos]
    have H:=integral_mono (hRow z).norm ((hAi.add (hTr z)).const_mul (B^2*Z z)) (fun x=>hTri x z)
    have HA:Integrable (fun x:E=>A x+W (x-c z)) μ:=hAi.add (hTr z)
    have HT:(∫x:E,W (x-c z) ∂μ)=(∫x:E,W x ∂μ):=by
      simpa only [sub_eq_add_neg,add_comm] using integral_add_left_eq_self (μ:=μ) W (-c z)
    have HH:(∫x:E,(B^2*Z z)*(A x+W (x-c z)) ∂μ)=(B^2*((∫x:E,A x ∂μ)+(∫x:E,W x ∂μ)))*Z z:=by
      rw [integral_const_mul,integral_add hAi (hTr z),HT]
      ring
    change (∫x:E,‖V (x,z)‖ ∂μ)≤(B^2*((∫x:E,A x ∂μ)+(∫x:E,W x ∂μ)))*Z z
    exact H.trans_eq HH
  have hV:Integrable V (μ.prod ν):=by
    have H:Integrable (V ∘ Prod.swap) (ν.prod μ):=(integrable_prod_iff (hVM.comp measurable_swap).aestronglyMeasurable).2
      ⟨Eventually.of_forall hRow,hOuter⟩
    have HP:= (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).integrable_comp_of_integrable H
    simpa [Function.comp_def] using HP
  refine ⟨hV,?_⟩
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have hMS:MeasurableSet {q:E×Y|q.1=c q.2}:=measurableSet_eq_fun measurable_fst (hc.comp measurable_snd)
  rw [ae_iff]
  change (μ.prod ν) {q:E×Y|¬q.1≠c q.2}=0
  simp only [ne_eq,not_not]
  rw [Measure.prod_apply_symm hMS]
  have hNull(z:Y):((fun x:E=>(x,z)) ⁻¹' {q:E×Y|q.1=c q.2})={c z}:=by ext x;simp
  simp_rw [hNull,measure_singleton,lintegral_zero]
#print axioms actual_london_compact_moving_coulomb
end
end LondonLower
