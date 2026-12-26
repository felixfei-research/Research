import LondonActualAtomicDirichletDomain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonAtomicCutoffCLM (χ:E→ℝ)(hχ:ContDiff ℝ 1 χ)
    {C K:ℝ}(hC:0≤C)(hK:0≤K)(hB:∀x:E,|χ x|≤C)(hD:∀x:E,‖londonAtomicGradient χ x‖≤K):
    LondonAtomicH1Graph μ→L[ℝ] LondonAtomicH1Graph μ:=
  let F:=ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)
  let G:=ContinuousLinearMap.snd ℝ (Lp ℝ 2 μ) (Lp E 2 μ)
  ((londonBoundedScalarCLM μ χ hχ.continuous.measurable hC hB).comp F).prod
    (((londonBoundedScalarCLM μ χ hχ.continuous.measurable hC hB).comp G)+
      ((londonBoundedVectorCLM μ (londonAtomicGradient χ) (london_atomic_gradient_actual χ hχ).1.aestronglyMeasurable hK hD).comp F))

lemma london_atomic_cutoff_graph_ae (χ:E→ℝ)(hχ:ContDiff ℝ 1 χ)
    {C K:ℝ}(hC:0≤C)(hK:0≤K)(hB:∀x:E,|χ x|≤C)(hD:∀x:E,‖londonAtomicGradient χ x‖≤K)
    (u:LondonAtomicH1Graph μ):
    let p:=londonAtomicCutoffCLM μ χ hχ hC hK hB hD u
    (∀ᵐx:E ∂μ,p.1 x=χ x*u.1 x) ∧
      (∀ᵐx:E ∂μ,p.2 x=χ x•u.2 x+u.1 x•londonAtomicGradient χ x):=by
  let hχm:=hχ.continuous.measurable
  let hVm:=(london_atomic_gradient_actual χ hχ).1.aestronglyMeasurable (μ:=μ)
  let a:=londonBoundedScalarL2 μ χ hχm hC hB u.1
  let b:=londonBoundedScalarL2 μ χ hχm hC hB u.2
  let c:=londonBoundedVectorL2 μ (londonAtomicGradient χ) hVm hK hD u.1
  change (∀ᵐx:E ∂μ,a x=χ x*u.1 x) ∧ (∀ᵐx:E ∂μ,(b+c) x=χ x•u.2 x+u.1 x•londonAtomicGradient χ x)
  constructor
  · exact (london_bounded_scalar_multiplier_memLp μ χ hχm hC hB u.1).coeFn_toLp
  · filter_upwards [Lp.coeFn_add b c,(london_bounded_scalar_multiplier_memLp μ χ hχm hC hB u.2).coeFn_toLp,
      (london_bounded_vector_multiplier_memLp μ (londonAtomicGradient χ) hVm hK hD u.1).coeFn_toLp] with x hx hb hc
    change (b+c) x=_
    rw [hx,Pi.add_apply]
    exact congrArg₂ (·+·) hb hc

/-- Multiplication of the actual H¹ closed graph by a compactly supported C¹
cutoff imposes the zero-Dirichlet physical domain with the exact product rule. -/
theorem actual_london_atomic_cutoff_to_dirichlet (χ:E→ℝ)(hχ:ContDiff ℝ 1 χ)
    {C K:ℝ}(hC:0≤C)(hK:0≤K)(hB:∀x:E,|χ x|≤C)(hD:∀x:E,‖londonAtomicGradient χ x‖≤K)
    (r ℓ:ℝ)(hr:r<ℓ)(hs:∀x:E,r≤‖x‖→χ x=0)
    (u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicClosedH1Set μ):
    londonAtomicCutoffCLM μ χ hχ hC hK hB hD u∈londonAtomicDirichlet μ ℓ:=by
  let M:=londonAtomicCutoffCLM μ χ hχ hC hK hB hD
  let S:Set (LondonAtomicH1Graph μ):=M ⁻¹' (londonAtomicDirichlet μ ℓ:Set (LondonAtomicH1Graph μ))
  have hS:IsClosed S:=(london_atomic_dirichlet_closed μ ℓ).preimage M.continuous
  have H:londonAtomicCoreSet μ⊆S:=by
    intro p hp
    obtain ⟨f,hf,hF,rfl⟩:=hp
    let g:=χ*f
    have hg:ContDiff ℝ 1 g:=hχ.mul hf
    have hG:HasCompactSupport g:=by
      obtain ⟨r,hR,hSupp⟩:=london_atomic_compact_radius f hF
      apply HasCompactSupport.intro (isCompact_closedBall (0:E) r)
      intro x hx
      have H:r≤‖x‖:=le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)
      simp [g,hSupp x H]
    have hEq:M (londonAtomicLiteralGraph μ f hf hF)=londonAtomicLiteralGraph μ g hg hG:=by
      have H:=london_atomic_cutoff_graph_ae μ χ hχ hC hK hB hD (londonAtomicLiteralGraph μ f hf hF)
      apply Prod.ext
      · apply Lp.ext
        filter_upwards [H.1,(hf.continuous.memLp_of_hasCompactSupport hF).coeFn_toLp,(hg.continuous.memLp_of_hasCompactSupport hG).coeFn_toLp] with x h1 h2 h3
        change (M (londonAtomicLiteralGraph μ f hf hF)).1 x=((hg.continuous.memLp_of_hasCompactSupport hG).toLp _) x
        rw [h1,h3]
        exact congrArg (χ x*·) h2
      · apply Lp.ext
        filter_upwards [H.2,(hf.continuous.memLp_of_hasCompactSupport hF).coeFn_toLp,
          (london_atomic_grad_memLp μ f hf hF).coeFn_toLp,(london_atomic_grad_memLp μ g hg hG).coeFn_toLp] with x h1 h2 h3 h4
        change (M (londonAtomicLiteralGraph μ f hf hF)).2 x=((london_atomic_grad_memLp μ g hg hG).toLp _) x
        rw [h1,h4]
        change χ x•((london_atomic_grad_memLp μ f hf hF).toLp _) x+((hf.continuous.memLp_of_hasCompactSupport hF).toLp _) x•londonAtomicGradient χ x=_
        rw [h3,h2]
        exact (london_ground_product_gradient χ f hχ hf x).symm
    change M (londonAtomicLiteralGraph μ f hf hF)∈londonAtomicDirichlet μ ℓ
    rw [hEq]
    exact london_atomic_dirichlet_core_mem μ ℓ r hr g hg hG (fun x hx=>by simp [g,hs x hx])
  exact closure_minimal H hS hu

lemma london_atomic_cov_ae (u:LondonAtomicH1Graph μ):
    ∀ᵐx:E ∂μ,(londonAtomicCovCLM μ u) x=u.2 x+u.1 x•londonGroundRadial x:=by
  change ∀ᵐx:E ∂μ,(u.2+londonAtomicRadialL2 μ u.1) x=_
  filter_upwards [Lp.coeFn_add u.2 (londonAtomicRadialL2 μ u.1),(london_atomic_radial_multiplier_memLp μ u.1).coeFn_toLp] with x h1 h2
  rw [h1,Pi.add_apply]
  exact congrArg (u.2 x+·) h2

/-- Exact physical covariant product rule; unlike a cutoff approximation, it
also holds for the unsmoothed hydrogen cusp in the closed H¹ graph. -/
theorem actual_london_atomic_cutoff_cov (χ:E→ℝ)(hχ:ContDiff ℝ 1 χ)
    {C K:ℝ}(hC:0≤C)(hK:0≤K)(hB:∀x:E,|χ x|≤C)(hD:∀x:E,‖londonAtomicGradient χ x‖≤K)
    (u:LondonAtomicH1Graph μ):
    ∀ᵐx:E ∂μ,(londonAtomicCovCLM μ (londonAtomicCutoffCLM μ χ hχ hC hK hB hD u)) x=
      χ x•(londonAtomicCovCLM μ u) x+u.1 x•londonAtomicGradient χ x:=by
  let p:=londonAtomicCutoffCLM μ χ hχ hC hK hB hD u
  have H:=london_atomic_cutoff_graph_ae μ χ hχ hC hK hB hD u
  change ∀ᵐx:E ∂μ,(londonAtomicCovCLM μ p) x=_
  filter_upwards [H.1,H.2,london_atomic_cov_ae μ p,london_atomic_cov_ae μ u] with x h1 h2 h3 h4
  rw [h3,h4,h1,h2,smul_add,smul_smul]
  abel

#print axioms actual_london_atomic_cutoff_to_dirichlet
#print axioms actual_london_atomic_cutoff_cov
end
end LondonLower
