import LondonActualMixedKernelLower
import LondonActualFinitePhysicalDipoleLower
import LondonActualUniformDependentDipoleTrace
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

/-- Actual finite physical full neutral Coulomb lower, with true dipole and
Taylor remainder included in one operator square completion. The leading
constant is the actual dipole response trace; no raw extensive remainder. -/
theorem actual_london_finite_physical_coulomb_lower (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g α ε B θ:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hAnalytic:LondonPhysicalDipoleInputs μ (fun x k=>⟪b k,x⟫_ℝ) ζ y s)
    (u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (hOrtho:∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)
    (hRot:∀i:S,∀U:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ U (u i none)=u i none)
    (hSupp:∀i,u i none∈londonAtomicDirichlet μ (A*Real.log (s i)))
    (hSmall:∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)
    (a:(s:S)→I s→ℝ)(ha0:∀s i,0≤a s i)(hGap:∀s i,g≤a s i)(ha:∀s i,g≤α*a s i)
    (hα:0<α)(hε:0<ε)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
    let κ:=12*C*A^2/R^2
    let η:=42*C*A^2/(g*R^2)
    let ell:=fun i=>A*Real.log (s i)
    let hEll:∀i,0≤ell i:=fun i=>(actual_london_log_dipole_small hA hR (hS i)).1
    let χ:=londonLocalCoordinate b ell
    let D:=fun i:S×Fin 3=>londonPhysicalCoordinateMatrix μ (fun t=>(u i.1 t).1)
      (χ i) (london_local_coordinate_measurable b ell i) (hEll i.1) (london_local_coordinate_bound b ell hEll i)
    let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
    let K:=londonModeDipoleKernel (fun i:Σs:S,I s=>i.1) T (fun i k=>D (i.1,k) (some i.2) none)
    let M:=165888*A^3
    let r:=768*M*R^(-7/2:ℝ)
    let W6:=londonWeight (fun i j=>dist (y i) (y j))
    let V:=londonAdaptiveTaylorPotential y ell
    (∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j)^2/(a i.1 i.2+a j.1 j.2))≤B →
    (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ →
      -‖v‖^2*(((1+ε)*B+(1+ε⁻¹)*(2*M^2/R*W6)/(2*g))/(2*α))≤
        (1-θ)*londonTensorFreeEnergy I a v+londonTensorPhysicalDipoleEnergy μ I (fun s t=>(u s t).1) T χ v+
        londonTensorPhysicalResidualEnergy μ I (fun s t=>(u s t).1) V v:=by
  intro C κ η ell hEll χ D T K M r W6 V hTrace hBudget
  have hEven(i:S):londonAtomicReflection μ (u i none)=u i none:=hRot i (LinearIsometryEquiv.neg ℝ)
  let home:=fun i:Σs:S,I s=>i.1
  let F:=fun c:LondonSiteOccupation home=>v ((londonTensorOccupationEquiv I).symm c)
  let X:=fun i:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) i.1 (D i)
  let P:=londonTensorVacuum I
  let Q:=londonTensorExcited I
  let lower:=fun i:S×Fin 3=>londonLowerBlock (P i.1) (Q i.1) (X i)
  let raise:=fun i:S×Fin 3=>londonRaiseBlock (P i.1) (Q i.1) (X i)
  have hs:∀i,0<s i:=fun i=>(show 0<R by linarith).trans_le (hS i)
  have hC:0≤C:=by unfold C;have H:=integral_nonneg (fun x=>sq_nonneg (ζ x)) (μ:=μ);positivity
  have hκ:0≤κ:=by unfold κ;positivity
  have hZero(i j:S×Fin 3)(h:i.1=j.1):T i j=0:=by simp [T,londonHessianTensor,h]
  have hD(i:S×Fin 3)(r t:Option (I i.1)):D i r t=D i t r:=
    london_physical_coordinate_matrix_symm μ (fun t=>(u i.1 t).1) _ _ _ _ r t
  have hK:=actual_london_dependent_dipole_kernel μ I (fun s i=>(u s i).1) hOrtho χ
    (london_local_coordinate_measurable b ell) ell hEll (london_local_coordinate_bound b ell hEll)
    (fun i=>(s i^3)⁻¹) (fun i=>inv_nonneg.mpr (pow_nonneg (hs i).le _))
    (show 0≤4*A^2/R^2 by positivity)
    (fun i=>(actual_london_log_dipole_small hA hR (hS i)).2) hC T hZero (actual_london_hessian_symm _ _)
    (fun p q=>actual_london_physical_weighted_dipole μ hDim _ ζ y s hs hSep hζ hInt hAnalytic p q)
  have hNorm(p q:(Σs:S,I s)→ℝ):|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q):=
    (hK.2.2 p q).trans_eq (by unfold κ;ring)
  have hCreation:=actual_london_tensor_creation_fock I D hD T hZero v
  change (1/2:ℝ)*(∑i,∑j,T i j*⟪v,lower i (lower j v)+raise i (raise j v)⟫_ℝ)=londonSitePairEnergy home F K at hCreation
  have hNon:=actual_london_physical_finite_nonpair μ I hDim b ζ y s hA hR hS hg hSep hζ hInt hAnalytic u hOrtho hEven a hGap v
  change |(1/2:ℝ)*(∑i,∑j,T i j*⟪v,X i (X j v)-(lower i (lower j v)+raise i (raise j v))⟫_ℝ)|≤
    η*londonTensorFreeEnergy I a v at hNon
  have hE:=london_tensor_dipole_energy_operator μ I (fun s i=>(u s i).1) hOrtho T hZero χ
    (london_local_coordinate_measurable b ell) ell hEll (london_local_coordinate_bound b ell hEll) v
  change londonTensorPhysicalDipoleEnergy μ I (fun s t=>(u s t).1) T χ v=(1/2:ℝ)*(∑i,∑j,T i j*⟪v,X i (X j v)⟫_ℝ) at hE
  simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib] at hNon
  rw [←hE,hCreation] at hNon
  have hComp:=actual_london_adaptive_taylor_compression μ I hDim u hOrtho y s hA hR hS hSep hSmall hSupp hRot
  let Cpair:=londonAdaptiveTaylorBound y s A
  let Apair:=londonAdaptiveTaylorMatrix μ I u y s hA hR hS hSep hSmall
  let L:=londonResidualModeKernel I Apair
  have hCp(i j:S):0≤Cpair i j:=london_adaptive_taylor_bound_nonneg y s hA hR hS i j
  have hCs(i j:S):Cpair i j=Cpair j i:=london_adaptive_taylor_bound_symm y s A i j
  have hC0(i:S):Cpair i i=0:=by simp [Cpair,londonAdaptiveTaylorBound]
  have hr:0≤r:=by unfold r M;positivity
  have hGeo:=actual_london_adaptive_taylor_geometry μ hDim y s hA hR hS hSep
  change (∀i,∑j,Cpair i j≤r)∧(∑i:S,∑j:S,(Cpair i j)^2)≤(2*M^2/R)*W6 at hGeo
  obtain ⟨hA0,hAS,hVacS,hVacT,hCross,hAN,hAE⟩:=hComp
  have hRes:=actual_london_global_residual_noncreation I Apair hA0 hAS hVacS hVacT Cpair hCp hCs hC0 hAN hr hg hGeo.1 a hGap v
  change |(1/2:ℝ)*(∑i:S,∑j:S,⟪v,londonFiniteTensorPairOperator (fun s=>Option (I s)) i j (Apair i j) v⟫_ℝ)-
    londonSitePairEnergy home F L|≤7*r/g*londonTensorFreeEnergy I a v at hRes
  rw [←hAE v] at hRes
  change |londonTensorPhysicalResidualEnergy μ I (fun s t=>(u s t).1) V v-londonSitePairEnergy home F L|≤
    7*r/g*londonTensorFreeEnergy I a v at hRes
  have hResK:=actual_london_residual_kernel_norm I Apair Cpair hCp hCs hAN hr hGeo.1 hCross
  have hResTrace:=actual_london_residual_kernel_square_trace I Apair Cpair hCp hAS hAN
  have hResTrace':(∑i:Σs:S,I s,∑j:Σs:S,I s,(L i j)^2)≤(2*M^2/R)*W6:=hResTrace.trans hGeo.2
  have hLo:=actual_london_mixed_kernel_lower I a v K L _ _ hg hκ hr ha0 ha hBudget hK.2.1 hK.1
    hResK.1 hResK.2.1 hNorm hResK.2.2 hNon hRes
  have hTr:=actual_london_mixed_kernel_trace I a K L hg hα hε hGap hTrace hResTrace'
  calc
    _≤ -‖v‖^2*((1/2:ℝ)*(∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j+L i j)^2/(α*a i.1 i.2+α*a j.1 j.2))):=
      mul_le_mul_of_nonpos_left hTr (neg_nonpos.mpr (sq_nonneg _))
    _≤_:=by rw [←mul_assoc];exact hLo

#print axioms actual_london_finite_physical_coulomb_lower
end
end LondonLower
