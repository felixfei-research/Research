import ASEPFiniteRangePhysicalHorizonLaws
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepPositiveSupportSymmetrizedClosure {G:Type*}[AddGroup G](S:Set G):
    AddSubgroup.closure (S∪{x| -x∈S})=AddSubgroup.closure S:=by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).2
    intro x hx
    rcases hx with h|h
    · exact AddSubgroup.subset_closure h
    · have H:(-x)∈AddSubgroup.closure S:=AddSubgroup.subset_closure h
      simpa using (AddSubgroup.closure S).neg_mem H
  · exact AddSubgroup.closure_mono Set.subset_union_left
theorem asepBrownianDiffusiveSqrtAtTop:Tendsto (fun T:NNReal=>Real.sqrt (T:ℝ)) atTop atTop:=by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop ((max 0 M)^2).toNNReal] with T hT
  have h:(max 0 M)^2≤(T:ℝ):=by
    have H:((((max 0 M)^2).toNNReal:NNReal):ℝ)≤(T:ℝ):=by exact_mod_cast hT
    simpa [Real.coe_toNNReal _ (sq_nonneg _)] using H
  have H:=Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (le_max_left _ _)] at H
  exact (le_max_right _ _).trans H
theorem asepFiniteRangePhysicalPaperFCLT (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}∪{z:Site|-z∈S∧0<p (-z)})=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate
    ∃A B C:ℝ,
      0<A∧0<C∧
      (∀k:Fin 2,∀T:NNReal,(∫a,F k T a ∂μ)=0)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F 0 T a)^2 ∂μ)) atTop (𝓝 (A^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F 1 T a)^2 ∂μ)) atTop (𝓝 (B^2+C^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,F 0 T a*F 1 T a ∂μ)) atTop (𝓝 (A*B)))∧
      (∀H:NNReal,0<H→Tendsto (fun T:NNReal=>asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 q.rate q.nonneg H (Real.sqrt (T:ℝ))) atTop
        (𝓝 (asepBrownianCadlagLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C)))):=by
  intro D q μ F
  have hg:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤:=by
    rw [←asepPositiveSupportSymmetrizedClosure]
    exact hgen
  obtain ⟨u,v,A,B,C,hA,hC,hGram,hCov,H⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalAllHorizonFCLTCovariance ρ hρ hρ1 S hS p hp hpos hv hg
  let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
  let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
  have h1:A^2=‖U‖^2:=by simpa [U] using hGram 1 0
  have h2:B^2+C^2=‖Z‖^2:=by simpa [Z] using hGram 0 1
  have h3:A*B=(inner ℂ U Z).re:=by
    have h:(A+B)^2+C^2=‖U+Z‖^2:=by simpa [U,Z] using hGram 1 1
    rw [norm_add_sq (𝕜:=ℂ)] at h
    change (A+B)^2+C^2=‖U‖^2+2*(inner ℂ U Z).re+‖Z‖^2 at h
    linarith [h1,h2]
  refine ⟨A,B,C,hA,hC,asepFiniteRangeMarkedCenteredDisplacementMeanZero D (asepFiniteRangeCarrierNonzero S hS) ρ hρ hρ1 q.rate q.nonneg,?_,?_⟩
  · rw [h1,h2,h3]
    exact hCov
  · intro H0 hH0
    rw [←asepBrownianHorizonCadlagLawScaling]
    exact (H H0 hH0).comp asepBrownianDiffusiveSqrtAtTop
#print axioms asepPositiveSupportSymmetrizedClosure
#print axioms asepBrownianDiffusiveSqrtAtTop
#print axioms asepFiniteRangePhysicalPaperFCLT
end
end ASEPTwoPin
