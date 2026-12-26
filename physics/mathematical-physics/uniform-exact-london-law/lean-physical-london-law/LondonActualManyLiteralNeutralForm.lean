import LondonActualManyLiteralSiteEnergy
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonManyLiteralShiftedForm (b:I→E)(W:S→E→ℝ)(e:S→ℝ)(f:(S→E)→ℝ):ℝ:=
  ∑i:S,((∫x:S→E,londonOneBodySiteDensity b f x i ∂londonManyMeasure μ S)-
    (∫x:S→E,W i (x i)*(f x)^2 ∂londonManyMeasure μ S)-
      e i*(∫x:S→E,(f x)^2 ∂londonManyMeasure μ S))

def londonManyLiteralNeutralCoulomb (y:S→E)(f:(S→E)→ℝ):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
    ∫x:S→E,londonNeutralPairPotential (y j-y i) (x i) (x j)*(f x)^2 ∂londonManyMeasure μ S)

/-- Authentic many-body graph mass and actual shifted kinetic+nuclear
energy, with shell term and local infimum subtraction, for arbitrary
compact C¹ physical spatial components. -/
theorem actual_london_many_literal_neutral_form (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (W:S→E→ℝ)(hW:∀i,Measurable (W i))(d:S→ℝ)(hd:∀i,0≤d i)
    (hB:∀i x,0≤W i x ∧ W i x≤d i)(e:S→ℝ)
    (f:(S→E)→ℝ)(hf:ContDiff ℝ 1 f)(hF:HasCompactSupport f):
    let G:=londonManyLiteralGraph μ f hf hF
    ‖G.1‖^2=(∫x:S→E,(f x)^2 ∂londonManyMeasure μ S) ∧
      londonManyNeutralBilinear μ W hW d hd hB e G G=londonManyLiteralShiftedForm μ b W e f:=by
  intro G
  let ν:=londonManyMeasure μ S
  have hMass:∀ᵐx ∂ν,G.1 x=f x:=(hf.continuous.memLp_of_hasCompactSupport hF).coeFn_toLp
  have hMnorm:‖G.1‖^2=(∫x:S→E,(f x)^2 ∂ν):=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hMass] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  refine ⟨hMnorm,?_⟩
  unfold londonManyNeutralBilinear londonManyLiteralShiftedForm
  apply Finset.sum_congr rfl
  intro i _
  have hCov:∀ᵐx ∂ν,G.2 i x=londonManyLiteralCov f i x:=
    (london_many_literal_cov_memLp μ f hf hF i).coeFn_toLp
  have hC:⟪G.2 i,G.2 i⟫_ℝ=(∫x:S→E,‖londonManyLiteralCov f i x‖^2 ∂ν):=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hCov] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  let M:=londonManyShellWeight μ i (W i) (hW i) (hd i) (hB i)
  have hShell:⟪M G.1,M G.1⟫_ℝ=(∫x:S→E,W i (x i)*(f x)^2 ∂ν):=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hMass,london_many_shell_ae μ i (W i) (hW i) (hd i) (hB i) G.1] with x hx hm
    change ⟪M G.1 x,M G.1 x⟫_ℝ=_
    rw [hm,hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hB i (x i)).1]
  rw [hC,actual_london_many_literal_site_energy μ hDim b f hf hF i,hShell,real_inner_self_eq_norm_sq,hMnorm]
  ring

/-- Literal compact C¹ real neutral component estimate, using the true
physical kinetic and nuclear terms rather than graph notation. The
retained neutral local energy can be used in defect absorption. -/
theorem actual_london_uniform_logcell_literal_neutral_C6_lower (hDim:Module.finrank ℝ E=3)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)
    {δ:ℝ}(hδ:0<δ):
    ∃θ:ℝ,0<θ ∧ θ<1 ∧ ∀C₀:ℝ,0≤C₀→∃R₀:ℝ,1<R₀ ∧
      ∀(S:Type v)[Fintype S][DecidableEq S],
      ∀(y:S→E)(s:S→ℝ),(∀i,R₀≤s i)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      let ℓ:=fun i=>24*Real.log (s i)
      let d:=fun i=>C₀/(ℓ i)^2
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      ∀(W:S→E→ℝ),∀hW:∀i,Measurable (W i),
      ∀hB:∀i x,0≤W i x ∧ W i x≤d i,
      (∀i x,‖x‖≤(ℓ i)/2→W i x=0)→
      (∀i (T:E≃ₗᵢ[ℝ] E) x,W i (T x)=W i x)→
      let e:=fun i=>londonNeutralDirichletInf μ (W i) (ℓ i)
      (∀i,|e i|≤δ*(s i^6)⁻¹) ∧
      ∀f:(S→E)→ℝ,ContDiff ℝ 1 f→
      (∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀x i,r i≤‖x i‖→f x=0)→
      -(∫x:S→E,(f x)^2 ∂londonManyMeasure μ S)*W6*(C6+δ)≤
        (1-θ)*londonManyLiteralShiftedForm μ b W e f+londonManyLiteralNeutralCoulomb μ y f:=by
  obtain ⟨θ,hθ,hθ1,hL⟩:=actual_london_uniform_logcell_neutral_C6_lower μ hDim hVolume b e₀ he₀ hδ
  refine ⟨θ,hθ,hθ1,?_⟩
  intro C₀ hC₀
  obtain ⟨R₀,hR₀,hR⟩:=hL C₀ hC₀
  refine ⟨R₀,hR₀,?_⟩
  intro S _ _ y s hs hSep ℓ d C6 W6 W hW hB hSupp hRot e
  obtain ⟨hBase,hLower⟩:=hR S y s hs hSep W hW hB hSupp hRot
  refine ⟨hBase,?_⟩
  intro f hf hSupport
  let p:londonManyCore ℓ (E:=E):=⟨f,hf,hSupport⟩
  let G:=londonManyCoreGraph μ ℓ p
  have hG:G∈londonManyDirichlet μ ℓ:=(LinearMap.range (londonManyCoreGraph μ ℓ)).le_topologicalClosure (LinearMap.mem_range_self _ p)
  have hF:HasCompactSupport f:=london_many_core_compact ℓ p
  have H:=hLower G hG
  have hLit:‖G.1‖^2=(∫x:S→E,(f x)^2 ∂londonManyMeasure μ S) ∧
      londonManyNeutralBilinear μ W hW d (fun i=>(hB i 0).1.trans (hB i 0).2) hB e G G=londonManyLiteralShiftedForm μ b W e f:=
    actual_london_many_literal_neutral_form μ hDim b W hW d (fun i=>(hB i 0).1.trans (hB i 0).2) hB e f hf hF
  obtain ⟨hMass,hForm⟩:=hLit
  rw [hMass,hForm] at H
  have hRead:∀ᵐx ∂londonManyMeasure μ S,G.1 x=f x:=(hf.continuous.memLp_of_hasCompactSupport hF).coeFn_toLp
  have hCoul:(1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
      ∫x:S→E,londonNeutralPairPotential (y j-y i) (x i) (x j)*(G.1 x)^2 ∂londonManyMeasure μ S)=londonManyLiteralNeutralCoulomb μ y f:=by
    unfold londonManyLiteralNeutralCoulomb
    congr 1;apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases h:i=j
    · simp [h]
    · simp only [if_neg h]
      apply integral_congr_ae
      filter_upwards [hRead] with x hx
      rw [hx]
  rw [hCoul] at H
  exact H

#print axioms actual_london_many_literal_neutral_form
#print axioms actual_london_uniform_logcell_literal_neutral_C6_lower
end
end LondonLower
