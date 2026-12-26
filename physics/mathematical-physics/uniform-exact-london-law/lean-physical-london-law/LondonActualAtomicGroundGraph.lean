import LondonActualAtomicClosedGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_compact_ground_hasSupport (n:ℕ):HasCompactSupport (londonCompactGroundApprox n:E→ℝ):=
  HasCompactSupport.intro (isCompact_closedBall (0:E) (2*((n:ℝ)+1))) (fun x hx=>london_compact_ground_approx_support n x
    (le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)))

lemma london_atomic_raw_memLp (hDim:Module.finrank ℝ E=3):
    MemLp (londonHydrogenRaw:E→ℝ) 2 μ:=
  (memLp_two_iff_integrable_sq (Real.continuous_exp.comp continuous_norm.neg).aestronglyMeasurable).2
    (actual_london_hydrogen_raw_mass μ hDim).1

def londonAtomicRawGroundL2 (hDim:Module.finrank ℝ E=3):Lp ℝ 2 μ:=(london_atomic_raw_memLp μ hDim).toLp _

def londonAtomicRawGroundGraph (hDim:Module.finrank ℝ E=3):LondonAtomicH1Graph μ:=
  (londonAtomicRawGroundL2 μ hDim,-londonAtomicRadialL2 μ (londonAtomicRawGroundL2 μ hDim))

def londonAtomicNormalizedGroundGraph (hDim:Module.finrank ℝ E=3):LondonAtomicH1Graph μ:=
  (londonAtomicGroundL2 μ hDim,-londonAtomicRadialL2 μ (londonAtomicGroundL2 μ hDim))

lemma london_compact_ground_graph_l2_convergence (hDim:Module.finrank ℝ E=3):
    Tendsto (fun n:ℕ=>(londonAtomicLiteralGraph μ (londonCompactGroundApprox n) (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)).1)
      atTop (𝓝 (londonAtomicRawGroundL2 μ hDim)):=by
  let g:=fun n:ℕ=>(londonCompactGroundApprox n:E→ℝ)
  let p:=fun n:ℕ=>londonAtomicLiteralGraph μ (g n) (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)
  let v:=londonAtomicRawGroundL2 μ hDim
  have hF(n:ℕ):MemLp (g n) 2 μ:=(london_compact_ground_approx_cd n).continuous.memLp_of_hasCompactSupport (london_compact_ground_hasSupport n)
  have hRaw:=london_atomic_raw_memLp μ hDim
  have Hread(n:ℕ):‖(p n).1-v‖^2=∫x:E,(g n x-londonHydrogenRaw x)^2 ∂μ:=by
    change ‖(hF n).toLp (g n)-hRaw.toLp _‖^2=_
    rw [←MemLp.toLp_sub,london_atomic_l2_norm_sq μ]
    simp [Real.norm_eq_abs]
  have hMeas(n:ℕ):AEStronglyMeasurable (fun x:E=>(g n x-londonHydrogenRaw x)^2) μ:=
    (((london_compact_ground_approx_cd n).continuous.sub (Real.continuous_exp.comp continuous_norm.neg)).pow 2).aestronglyMeasurable
  have hBd(n:ℕ):∀x:E,‖(g n x-londonHydrogenRaw x)^2‖≤londonHydrogenRaw x^2:=by
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have H:=london_compact_ground_approx_bound n x
    have HV:|g n x-londonHydrogenRaw x|≤londonHydrogenRaw x:=by rw [abs_of_nonpos (sub_nonpos.mpr H.2)];linarith only [H.1]
    have H2:=pow_le_pow_left₀ (abs_nonneg _) HV 2
    simpa [sq_abs] using H2
  have hLim(x:E):Tendsto (fun n:ℕ=>(g n x-londonHydrogenRaw x)^2) atTop (𝓝 (0:ℝ)):=by
    simpa using ((london_compact_ground_approx_limit x).sub_const (londonHydrogenRaw x)).pow 2
  have H:=tendsto_integral_of_dominated_convergence (fun x:E=>londonHydrogenRaw x^2) hMeas hRaw.integrable_sq (fun n=>Eventually.of_forall (hBd n)) (Eventually.of_forall hLim)
  simp only [integral_zero] at H
  have H2:Tendsto (fun n:ℕ=>‖(p n).1-v‖^2) atTop (𝓝 (0:ℝ)):=by simpa only [Hread] using H
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have HS:=H2.sqrt
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using HS

lemma london_compact_ground_graph_cov_convergence (hDim:Module.finrank ℝ E=3):
    Tendsto (fun n:ℕ=>londonAtomicCovCLM μ (londonAtomicLiteralGraph μ (londonCompactGroundApprox n) (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)))
      atTop (𝓝 (0:Lp E 2 μ)):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let g:=fun n:ℕ=>(londonCompactGroundApprox n:E→ℝ)
  let p:=fun n:ℕ=>londonAtomicLiteralGraph μ (g n) (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)
  let F:=fun n:ℕ=>fun x:E=>londonGroundCovGradient (g n) x
  have hF(n:ℕ):MemLp (F n) 2 μ:=by
    have hG:MemLp (g n) 2 μ:=(london_compact_ground_approx_cd n).continuous.memLp_of_hasCompactSupport (london_compact_ground_hasSupport n)
    have hV:MemLp (londonAtomicGradient (g n)) 2 μ:=london_atomic_grad_memLp μ _ (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)
    have hR:Measurable (londonGroundRadial:E→E):=continuous_norm.measurable.inv.smul measurable_id
    have hRlp:MemLp (fun x:E=>g n x•londonGroundRadial x) 2 μ:=hG.mono (hG.1.smul hR.aestronglyMeasurable)
      (Eventually.of_forall (fun x=>by rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (london_ground_radial_norm_le x)))
    exact hV.add hRlp
  have hRead(n:ℕ):‖londonAtomicCovCLM μ (p n)‖^2=∫x:E,‖F n x‖^2 ∂μ:=by
    have hEq:londonAtomicCovCLM μ (p n)=(hF n).toLp _:=by
      change (p n).2+londonAtomicRadialL2 μ (p n).1=_
      apply Lp.ext
      unfold p londonAtomicLiteralGraph londonAtomicRadialL2
      have hG:MemLp (g n) 2 μ:=(london_compact_ground_approx_cd n).continuous.memLp_of_hasCompactSupport (london_compact_ground_hasSupport n)
      have hV:=london_atomic_grad_memLp μ (g n) (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)
      filter_upwards [hG.coeFn_toLp,hV.coeFn_toLp,(hF n).coeFn_toLp,(london_atomic_radial_multiplier_memLp μ (hG.toLp _)).coeFn_toLp,
        Lp.coeFn_add (hV.toLp _) ((london_atomic_radial_multiplier_memLp μ (hG.toLp _)).toLp _)] with x ha hb hc hd he
      rw [he]
      change (hV.toLp _ x)+((london_atomic_radial_multiplier_memLp μ (hG.toLp _)).toLp _ x)=(hF n).toLp _ x
      rw [hb,hd,ha,hc]
      rfl
    rw [hEq,london_atomic_l2_norm_sq μ]
  have hMeas(n:ℕ):AEStronglyMeasurable (fun x:E=>‖F n x‖^2) μ:=(hF n).norm.integrable_sq.1
  have hBound(n:ℕ)(x:E):‖‖F n x‖^2‖≤100*(londonHydrogenRaw x)^2:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have H:=pow_le_pow_left₀ (norm_nonneg _) (london_compact_ground_cov_bound n x) 2
    norm_num [mul_pow] at H
    exact H
  have hRaw:=london_atomic_raw_memLp μ hDim
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff];simpa using (measure_singleton (μ:=μ) (0:E))
  have hLim:∀ᵐx:E ∂μ,Tendsto (fun n:ℕ=>‖F n x‖^2) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [hAE] with x hx
    have H:=(london_compact_ground_cov_limit x hx).norm.pow 2
    simpa using H
  have H:=tendsto_integral_of_dominated_convergence _ hMeas (hRaw.integrable_sq.const_mul 100) (fun n=>Eventually.of_forall (hBound n)) hLim
  simp only [integral_zero] at H
  have H2:Tendsto (fun n:ℕ=>‖londonAtomicCovCLM μ (p n)‖^2) atTop (𝓝 (0:ℝ)):=by simpa only [hRead] using H
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have HS:=H2.sqrt
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using HS

/-- The genuine physical unsmoothed hydrogen ground is in the closed
atomic graph and has exactly zero shifted Coulomb form. -/
theorem actual_london_raw_ground_graph (hDim:Module.finrank ℝ E=3):
    londonAtomicRawGroundGraph μ hDim∈londonAtomicClosedH1Set μ ∧
    londonAtomicGraphEnergy μ (londonAtomicRawGroundGraph μ hDim)=0:=by
  let p:=fun n:ℕ=>londonAtomicLiteralGraph μ (londonCompactGroundApprox n) (london_compact_ground_approx_cd n) (london_compact_ground_hasSupport n)
  let u:=londonAtomicRawGroundGraph μ hDim
  have hF:Tendsto (fun n:ℕ=>(p n).1) atTop (𝓝 u.1):=london_compact_ground_graph_l2_convergence μ hDim
  have hD:=london_compact_ground_graph_cov_convergence μ hDim
  have hR:=((londonAtomicRadialCLM μ).continuous.tendsto u.1).comp hF
  have hG:Tendsto (fun n:ℕ=>(p n).2) atTop (𝓝 u.2):=by
    have H:=hD.sub hR
    have Hread:∀n:ℕ,londonAtomicCovCLM μ (p n)-londonAtomicRadialCLM μ (p n).1=(p n).2:=by
      intro n
      change (p n).2+londonAtomicRadialL2 μ (p n).1-londonAtomicRadialL2 μ (p n).1=(p n).2
      exact add_sub_cancel_right _ _
    change Tendsto (fun n:ℕ=>londonAtomicCovCLM μ (p n)-londonAtomicRadialCLM μ (p n).1) atTop (𝓝 (0-londonAtomicRadialCLM μ u.1)) at H
    simp_rw [Hread,_root_.zero_sub] at H
    exact H
  have hT:Tendsto p atTop (𝓝 u):=by simpa using hF.prod_mk_nhds hG
  refine ⟨isClosed_closure.mem_of_tendsto hT (Eventually.of_forall (fun n=>london_atomic_core_in_closed μ _ _ _)),?_⟩
  unfold londonAtomicGraphEnergy londonAtomicRawGroundGraph
  change ‖-londonAtomicRadialL2 μ (londonAtomicRawGroundL2 μ hDim)+londonAtomicRadialL2 μ (londonAtomicRawGroundL2 μ hDim)‖^2/2=0
  simp

#print axioms actual_london_raw_ground_graph
end
end LondonLower
