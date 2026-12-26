import LondonActualAtomicWeakGraph
import LondonActualAtomicGroundGraph
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonAtomicCoulombWeight (x:E):ℝ:=Real.sqrt ‖x‖⁻¹

lemma london_atomic_coulomb_core_memLp (hDim:Module.finrank ℝ E=3)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    MemLp (fun x:E=>londonAtomicCoulombWeight x*f x) 2 μ:=by
  obtain ⟨R,hR,hSupp⟩:=london_atomic_compact_radius f hS
  have hCS:HasCompactSupport (fun x:E=>(f x)^2):=HasCompactSupport.intro (isCompact_closedBall (0:E) R)
    (fun x hx=>by rw [hSupp x (le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)),zero_pow (by norm_num:2≠0)])
  obtain ⟨B,_,hBd⟩:=london_continuous_compact_bound _ (hf.continuous.pow 2) hCS
  have H:=actual_london_shifted_coulomb_integrable μ hDim (fun x:E=>(f x)^2) (hf.continuous.pow 2) hBd (R:=R) (fun x hx=>by simp [hSupp x hx]) (0:E)
  have hPot:Integrable (fun x:E=>‖x‖⁻¹*(f x)^2) μ:=by simpa [londonCoulombKernel] using H
  have hW:Measurable (londonAtomicCoulombWeight:E→ℝ):=Real.continuous_sqrt.measurable.comp continuous_norm.measurable.inv
  apply (memLp_two_iff_integrable_sq (hW.mul hf.continuous.measurable).aestronglyMeasurable).2
  convert hPot using 1
  funext x
  rw [mul_pow]
  unfold londonAtomicCoulombWeight
  rw [Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg x))]

def londonAtomicCoulombCoreL2 (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):Lp ℝ 2 μ:=
  (london_atomic_coulomb_core_memLp μ hDim f hf hS).toLp _

lemma london_atomic_coulomb_core_norm (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    ‖londonAtomicCoulombCoreL2 μ hDim f hf hS‖^2=∫x:E,‖x‖⁻¹*(f x)^2 ∂μ:=by
  unfold londonAtomicCoulombCoreL2
  rw [london_atomic_l2_norm_sq μ]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Real.norm_eq_abs,sq_abs,mul_pow]
  unfold londonAtomicCoulombWeight
  rw [Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg x))]

lemma london_atomic_form_core_energy_decomp (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    let p:=londonAtomicLiteralGraph μ f hf hS
    londonAtomicGraphEnergy μ p=(‖p.2‖^2+‖p.1‖^2)/2-‖londonAtomicCoulombCoreL2 μ hDim f hf hS‖^2:=by
  intro p
  rw [london_atomic_literal_energy μ hDim b f hf hS,london_atomic_coulomb_core_norm μ hDim f hf hS]
  unfold p londonAtomicLiteralGraph
  rw [london_atomic_l2_norm_sq μ,london_atomic_l2_norm_sq μ]
  simp_rw [Real.norm_eq_abs,sq_abs]
  unfold londonAtomicForm
  simp_rw [london_atomic_density_gradient b f hf]
  have hV:= (london_atomic_grad_memLp μ f hf hS).norm.integrable_sq
  have hFoo:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hS
  have hF2:=hFoo.integrable_sq
  have HP:Integrable (fun x:E=>‖x‖⁻¹*(f x)^2) μ:=by
    have H:=(london_atomic_coulomb_core_memLp μ hDim f hf hS).integrable_sq
    convert H using 1
    funext x
    rw [mul_pow]
    unfold londonAtomicCoulombWeight
    rw [Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg x))]
  have hEq:(fun x:E=>(1/2:ℝ)*(‖londonAtomicGradient f x‖^2+(1-2*‖x‖⁻¹)*(f x)^2))=
      fun x:E=>(‖londonAtomicGradient f x‖^2+(f x)^2)/2-‖x‖⁻¹*(f x)^2:=by funext x;ring
  rw [hEq]
  change (∫x:E,((fun x:E=>‖londonAtomicGradient f x‖^2)+(fun x:E=>(f x)^2)) x/2-‖x‖⁻¹*(f x)^2 ∂μ)=_
  rw [integral_sub ((hV.add hF2).div_const 2) HP,integral_div]
  simp only [Pi.add_apply]
  rw [integral_add hV hF2]

/-- Actual weighted Coulomb L² multiplier is bounded on core in the
physical H¹ graph norm. -/
lemma london_atomic_coulomb_graph_bound (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    ‖londonAtomicCoulombCoreL2 μ hDim f hf hS‖≤‖londonAtomicLiteralGraph μ f hf hS‖:=by
  let p:=londonAtomicLiteralGraph μ f hf hS
  have H:=london_atomic_form_core_energy_decomp μ hDim b f hf hS
  dsimp only at H
  have HQ:0≤londonAtomicGraphEnergy μ p:=by unfold londonAtomicGraphEnergy;positivity
  have h1:=pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2:=pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  change londonAtomicGraphEnergy μ p=(‖p.2‖^2+‖p.1‖^2)/2-‖londonAtomicCoulombCoreL2 μ hDim f hf hS‖^2 at H
  nlinarith only [H,HQ,h1,h2,norm_nonneg p,norm_nonneg (londonAtomicCoulombCoreL2 μ hDim f hf hS)]

lemma london_atomic_literal_graph_sub (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hF:HasCompactSupport f)(hG:HasCompactSupport g):
    londonAtomicLiteralGraph μ (f-g) (hf.sub hg) (hF.sub hG)=londonAtomicLiteralGraph μ f hf hF-londonAtomicLiteralGraph μ g hg hG:=by
  apply Prod.ext
  · exact MemLp.toLp_sub (hf.continuous.memLp_of_hasCompactSupport hF) (hg.continuous.memLp_of_hasCompactSupport hG)
  · have H:∀x:E,londonAtomicGradient (f-g) x=londonAtomicGradient f x-londonAtomicGradient g x:=by
      intro x
      have H:=((london_atomic_gradient_actual f hf).2 x).sub ((london_atomic_gradient_actual g hg).2 x)
      have HH:HasFDerivAt (f-g) (innerSL ℝ (londonAtomicGradient f x-londonAtomicGradient g x)) x:=by convert H using 1;simp
      exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (f-g) (hf.sub hg)).2 x).unique HH)
    change ((london_atomic_grad_memLp μ (f-g) (hf.sub hg) (hF.sub hG)).toLp _)=(london_atomic_grad_memLp μ f hf hF).toLp _-(london_atomic_grad_memLp μ g hg hG).toLp _
    rw [←MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact Eventually.of_forall H

lemma london_atomic_coulomb_core_sub (hDim:Module.finrank ℝ E=3)(f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hF:HasCompactSupport f)(hG:HasCompactSupport g):
    londonAtomicCoulombCoreL2 μ hDim (f-g) (hf.sub hg) (hF.sub hG)=
      londonAtomicCoulombCoreL2 μ hDim f hf hF-londonAtomicCoulombCoreL2 μ hDim g hg hG:=by
  unfold londonAtomicCoulombCoreL2
  rw [←MemLp.toLp_sub]
  apply MemLp.toLp_congr
  filter_upwards [] with x
  simp [Pi.sub_apply,mul_sub]

/-- Closed physical atomic form has the actual singular Coulomb
weighted potential, not just an abstract covariant derivative
extension. The actual L²-weighted potential is obtained by Cauchy
completion and an a.e. double subsequence identity. -/
theorem actual_london_closed_atomic_coulomb_form (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicClosedH1Set μ):
    Integrable (fun x:E=>‖x‖⁻¹*(u.1 x)^2) μ ∧
      londonAtomicGraphEnergy μ u=(‖u.2‖^2+‖u.1‖^2)/2-(∫x:E,‖x‖⁻¹*(u.1 x)^2 ∂μ):=by
  obtain ⟨p,hp,hT⟩:=mem_closure_iff_seq_limit.mp hu
  have H(n:ℕ):∃(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f),p n=londonAtomicLiteralGraph μ f hf hS:=hp n
  choose f hf hS hread using H
  let q:=fun n:ℕ=>londonAtomicCoulombCoreL2 μ hDim (f n) (hf n) (hS n)
  have hDiff(n k:ℕ):‖q n-q k‖≤‖p n-p k‖:=by
    unfold q
    rw [←london_atomic_coulomb_core_sub μ hDim, hread n,hread k,←london_atomic_literal_graph_sub μ]
    exact london_atomic_coulomb_graph_bound μ hDim b _ ((hf n).sub (hf k)) ((hS n).sub (hS k))
  have hPC:=hT.cauchySeq
  have hQC:CauchySeq q:=by
    rw [Metric.cauchySeq_iff] at hPC ⊢
    intro ε hε
    obtain ⟨N,hN⟩:=hPC ε hε
    exact ⟨N,fun m hm n hn=>(by rw [dist_eq_norm,dist_eq_norm];exact hDiff m n : dist (q m) (q n)≤dist (p m) (p n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨v,hV⟩:=cauchySeq_tendsto_of_complete hQC
  have hWave:Tendsto (fun n:ℕ=>(p n).1) atTop (𝓝 u.1):=continuous_fst.continuousAt.tendsto.comp hT
  obtain ⟨s,hs,hWa⟩:=(tendstoInMeasure_of_tendsto_Lp hWave).exists_seq_tendsto_ae
  obtain ⟨t,ht,hVa⟩:=(tendstoInMeasure_of_tendsto_Lp (hV.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have hFns:∀ᵐx:E ∂μ,∀n:ℕ,(p n).1 x=f n x:=by
    rw [ae_all_iff]
    intro n
    rw [hread n]
    exact ((hf n).continuous.memLp_of_hasCompactSupport (hS n):MemLp (f n) 2 μ).coeFn_toLp
  have hQns:∀ᵐx:E ∂μ,∀n:ℕ,q n x=londonAtomicCoulombWeight x*f n x:=by
    rw [ae_all_iff]
    intro n
    exact (london_atomic_coulomb_core_memLp μ hDim (f n) (hf n) (hS n)).coeFn_toLp
  have hEq:∀ᵐx:E ∂μ,v x=londonAtomicCoulombWeight x*u.1 x:=by
    filter_upwards [hWa,hVa,hFns,hQns] with x hx hy hxf hxq
    have H:=hx.comp ht.tendsto_atTop
    change Tendsto (fun n:ℕ=>(p (s (t n))).1 x) atTop (𝓝 (u.1 x)) at H
    simp_rw [hxf] at H
    change Tendsto (fun n:ℕ=>q (s (t n)) x) atTop (𝓝 (v x)) at hy
    simp_rw [hxq] at hy
    exact tendsto_nhds_unique hy (H.const_mul (londonAtomicCoulombWeight x))
  have hVmem:MemLp (fun x:E=>londonAtomicCoulombWeight x*u.1 x) 2 μ:=MemLp.ae_eq hEq (Lp.memLp v)
  have hInt:Integrable (fun x:E=>‖x‖⁻¹*(u.1 x)^2) μ:=by
    convert hVmem.integrable_sq using 1
    funext x
    rw [mul_pow]
    unfold londonAtomicCoulombWeight
    rw [Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg x))]
  refine ⟨hInt,?_⟩
  have hVl2:v=hVmem.toLp _:=by
    apply Lp.ext
    filter_upwards [hEq,hVmem.coeFn_toLp] with x hx hy
    exact hx.trans hy.symm
  have hNorm:‖v‖^2=∫x:E,‖x‖⁻¹*(u.1 x)^2 ∂μ:=by
    rw [hVl2,london_atomic_l2_norm_sq μ]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Real.norm_eq_abs,sq_abs,mul_pow]
    unfold londonAtomicCoulombWeight
    rw [Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg x))]
  have hE(n:ℕ):londonAtomicGraphEnergy μ (p n)=(‖(p n).2‖^2+‖(p n).1‖^2)/2-‖q n‖^2:=by
    rw [hread n]
    exact london_atomic_form_core_energy_decomp μ hDim b (f n) (hf n) (hS n)
  have hQ:Tendsto (fun n:ℕ=>londonAtomicGraphEnergy μ (p n)) atTop (𝓝 (londonAtomicGraphEnergy μ u)):=
    (((londonAtomicCovCLM μ).continuous.norm.pow 2).div_const 2).continuousAt.tendsto.comp hT
  have hW:Tendsto (fun n:ℕ=>(‖(p n).2‖^2+‖(p n).1‖^2)/2-‖q n‖^2) atTop (𝓝 ((‖u.2‖^2+‖u.1‖^2)/2-‖v‖^2)):=by
    have H2:Tendsto (fun n:ℕ=>(p n).2) atTop (𝓝 u.2):=continuous_snd.continuousAt.tendsto.comp hT
    exact (((H2.norm.pow 2).add (hWave.norm.pow 2)).div_const 2).sub (hV.norm.pow 2)
  have H:=tendsto_nhds_unique hQ (by simpa only [←hE] using hW)
  exact H.trans (by rw [hNorm])

#print axioms actual_london_closed_atomic_coulomb_form
end
end LondonLower
