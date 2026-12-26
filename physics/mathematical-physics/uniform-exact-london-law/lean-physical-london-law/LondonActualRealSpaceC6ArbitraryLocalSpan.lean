import LondonActualC6ArbitraryLocalSpan
import LondonActualRealSpaceWeightedDipole

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Module
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S:Type*} [Fintype S] [DecidableEq S]

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Physical lower-bound assembly expressed in terms of its single weighted interaction bound, now obtained by the separate real-space kernel theorem. -/
theorem actual_london_neutral_weighted_dipole_remainder (hDim:Module.finrank ℝ E=3)
    (coord:E→Fin 3→ℝ)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g H0:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hWeighted:∀p q:S×Fin 3→ℝ, |tensorPair (londonHessianTensor coord y) p q|≤
      (256*Real.pi*(∫x,(ζ x)^2 ∂μ))*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) p)*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) q))
    (P Q:S→H→ₗ[ℝ]H)(X:S×Fin 3→H→ₗ[ℝ]H)(v:H)
    (hBlocks:LondonNeutralPhysicalBlocks (fun i=>A*Real.log (s i)) P Q X)
    (hGap:g*(∑i,‖Q i v‖^2)≤H0):
    let T:=londonHessianTensor coord y
    let b:=fun i:S×Fin 3=>londonLowerBlock (P i.1) (Q i.1) (X i)
    let bd:=fun i:S×Fin 3=>londonRaiseBlock (P i.1) (Q i.1) (X i)
    |(1/2:ℝ)*(∑i,∑j,T i j*inner ℝ v (X i (X j v)-(b i (b j v)+bd i (bd j v))))|≤
      (42*(256*Real.pi*(∫x,(ζ x)^2 ∂μ))*A^2/(g*R^2))*H0:=by
  let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
  have hC:0≤C:=by unfold C; have h:=integral_nonneg (fun x=>sq_nonneg (ζ x)) (μ:=μ);positivity
  have hR0:0<R:=by linarith
  have hs:∀i,0<s i:=fun i=>hR0.trans_le (hS i)
  have hσ:0≤4*A^2/R^2:=by positivity
  have H:=actual_london_nonpair_relative_bound s (fun i=>A*Real.log (s i))
    (londonHessianTensor coord y) P Q X v hC hσ hs
    (fun i=>(actual_london_log_dipole_small hA hR (hS i)).1)
    (fun i=>(actual_london_log_dipole_small hA hR (hS i)).2)
    hWeighted
    (fun i j hij=>by simp [londonHessianTensor,hij])
    hBlocks.Pnorm hBlocks.Qnorm hBlocks.Xnorm hBlocks.partition hBlocks.parity
    hBlocks.adj hBlocks.self hBlocks.comm1 hBlocks.comm2 hBlocks.comm3
  have hG:(∑i,‖Q i v‖^2)≤H0/g:=(le_div_iff₀ hg).2 (by nlinarith only [hGap])
  have hCG:=mul_le_mul_of_nonneg_left hG (show 0≤(21/2:ℝ)*C*(4*A^2/R^2) by positivity)
  refine H.trans (hCG.trans_eq ?_)
  unfold C
  field_simp [hg.ne',hR0.ne']
  <;> ring

#print axioms actual_london_neutral_weighted_dipole_remainder
end
end LondonLower

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

/-- Physical lower-bound assembly expressed in terms of its single weighted interaction bound, now obtained by the separate real-space kernel theorem. -/
theorem actual_london_weighted_finite_nonpair (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hWeighted:∀p q:S×Fin 3→ℝ, |tensorPair (londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y) p q|≤
      (256*Real.pi*(∫x,(ζ x)^2 ∂μ))*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) p)*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) q))
    (u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (hOrtho:∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)
    (hEven:∀s,londonAtomicReflection μ (u s none)=u s none)
    (a:(s:S)→I s→ℝ)(hGap:∀s i,g≤a s i)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let ell:=fun i=>A*Real.log (s i)
    let hEll:∀i,0≤ell i:=fun i=>(actual_london_log_dipole_small hA hR (hS i)).1
    let D:=fun i:S×Fin 3=>londonPhysicalCoordinateMatrix μ (fun t=>(u i.1 t).1)
      (londonLocalCoordinate b ell i) (london_local_coordinate_measurable b ell i) (hEll i.1)
      (london_local_coordinate_bound b ell hEll i)
    let X:=fun i:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) i.1 (D i)
    let P:=londonTensorVacuum I
    let Q:=londonTensorExcited I
    let lower:=fun i:S×Fin 3=>londonLowerBlock (P i.1) (Q i.1) (X i)
    let raise:=fun i:S×Fin 3=>londonRaiseBlock (P i.1) (Q i.1) (X i)
    let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
    |(1/2:ℝ)*(∑i,∑j,T i j*⟪v,X i (X j v)-(lower i (lower j v)+raise i (raise j v))⟫_ℝ)|≤
      (42*(256*Real.pi*(∫x,(ζ x)^2 ∂μ))*A^2/(g*R^2))*londonTensorFreeEnergy I a v:=by
  intro ell hEll D X P Q lower raise T
  have hD(i:S×Fin 3)(r t:Option (I i.1)):D i r t=D i t r:=
    london_physical_coordinate_matrix_symm μ (fun t=>(u i.1 t).1) _ _ _ _ r t
  have hD0(i:S×Fin 3):D i none none=0:=by
    unfold D londonPhysicalCoordinateMatrix
    rw [real_inner_comm]
    exact actual_london_local_dipole_even_vanish μ b ell hEll i (u i.1 none) (u i.1 none) (hEven _) (hEven _)
  have hNorm(i:S×Fin 3)(f:Option (I i.1)→ℝ): (∑r:Option (I i.1),(∑t:Option (I i.1),D i r t*f t)^2)≤
      ell i.1^2*∑r:Option (I i.1),(f r)^2:=
    actual_london_physical_coordinate_compression μ (fun t=>(u i.1 t).1) (hOrtho i.1) _ _ _ _ f
  have hBlocks:LondonNeutralPhysicalBlocks ell P Q X:=
    actual_london_finite_tensor_dipole_blocks I ell hEll D hD hD0 hNorm
  exact actual_london_neutral_weighted_dipole_remainder μ hDim _ ζ y s hA hR hS hg hSep hζ hInt hWeighted
    P Q X v hBlocks (london_tensor_excited_gap I a hg hGap v)

#print axioms actual_london_weighted_finite_nonpair
end
end LondonLower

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

/-- Physical lower-bound assembly expressed in terms of its single weighted interaction bound, now obtained by the separate real-space kernel theorem. -/
theorem actual_london_finite_weighted_coulomb_lower (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g α ε B θ:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hWeighted:∀p q:S×Fin 3→ℝ, |tensorPair (londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y) p q|≤
      (256*Real.pi*(∫x,(ζ x)^2 ∂μ))*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) p)*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) q))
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
    hWeighted
  have hNorm(p q:(Σs:S,I s)→ℝ):|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q):=
    (hK.2.2 p q).trans_eq (by unfold κ;ring)
  have hCreation:=actual_london_tensor_creation_fock I D hD T hZero v
  change (1/2:ℝ)*(∑i,∑j,T i j*⟪v,lower i (lower j v)+raise i (raise j v)⟫_ℝ)=londonSitePairEnergy home F K at hCreation
  have hNon:=actual_london_weighted_finite_nonpair μ I hDim b ζ y s hA hR hS hg hSep hζ hInt hWeighted u hOrtho hEven a hGap v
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

#print axioms actual_london_finite_weighted_coulomb_lower
end
end LondonLower

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 25000000
set_option linter.unusedSectionVars false
universe v w
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Physical lower-bound assembly expressed in terms of its single weighted interaction bound, now obtained by the separate real-space kernel theorem. -/
theorem actual_london_finite_weighted_C6_lower (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(ε:ℝ)(hε:0<ε):
    ∃L₀ β:ℝ,0<L₀ ∧ 0<β ∧
      ∀(S:Type v) [Fintype S] [DecidableEq S],∀(I:S→Type w) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)],
      ∀(y:S→E)(s:S→ℝ)(ζ:E→ℝ){A R g α θ:ℝ},
      (0≤A)→(1≤R)→(∀i,R≤s i)→(0<g)→(0<α)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      (∀i,L₀≤A*Real.log (s i))→
      (∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)→
      (∀z,1≤‖z‖→ζ z=0)→Integrable (fun x=>(ζ x)^2) μ→
      (∀p q:S×Fin 3→ℝ, |tensorPair (londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y) p q|≤
      (256*Real.pi*(∫x,(ζ x)^2 ∂μ))*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) p)*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) q))→
      ∀(u:(s:S)→Option (I s)→LondonAtomicH1Graph μ),
      (∀i j,u i j∈londonAtomicDirichlet μ (A*Real.log (s i)))→
      (∀i:S,∀T:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ T (u i none)=u i none)→
      (∀s i,londonAtomicReflection μ (u s (some i))=u s (some i) ∨ londonAtomicReflection μ (u s (some i))= -(u s (some i)))→
      (∀s,londonWeightedSecondMoment μ (fun x:E=>(u s none).1 x-(londonAtomicGroundL2 μ hDim) x)≤β)→
      ∀(a:(s:S)→I s→ℝ),(∀s i,g≤a s i)→(∀s i,g≤α*a s i)→
      (∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)→
      ∀(W:S→E→ℝ),∀hW:∀s,Measurable (W s),∀d:S→ℝ,∀hd:∀s,0≤d s,
      (∀s,d s≤β)→∀hWB:∀s x,0≤W s x ∧ W s x≤d s,
      ∀e:S→ℝ,(∀s,|e s|≤β)→
      (∀s i j,londonNeutralBilinear μ (W s) (hW s) (hd s) (hWB s) (u s i) (u s j)-
        e s*⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then i.elim 0 (a s) else 0)→
      let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
      let κ:=12*C*A^2/R^2
      let η:=42*C*A^2/(g*R^2)
      let M:=165888*A^3
      let r:=768*M*R^(-7/2:ℝ)
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ →
      ∀v:LondonTensorH I,
      -‖v‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)≤
        (1-θ)*londonTensorFreeEnergy I a v+
        londonTensorPhysicalCoulombEnergy μ I (fun s t=>(u s t).1) y v:=by
  obtain ⟨L₀,β,hL₀,hβ,hResponse⟩:=actual_london_uniform_dependent_dipole_trace μ hDim b e₀ he₀ ε hε
  refine ⟨L₀,β,hL₀,hβ,?_⟩
  intro S _ _ I _ _ y s ζ A R g α θ hA hR hS hg hα hSep hEll hSmall hζ hInt hWeighted u hSupp hRot hParity hMoment a hGap ha hOrtho W hW d hd hdβ hWB e he hDiag C κ η M r C6 W6 hBudget v
  let ell:=fun i=>A*Real.log (s i)
  have hE:∀i,0<ell i:=fun i=>hL₀.trans_le (hEll i)
  have hDist(i j:S)(h:i≠j):0<dist (y i) (y j):=(zero_lt_one.trans_le hR).trans_le ((hS i).trans (hSep i j h))
  have hEven(i:S):londonAtomicReflection μ (u i none)=u i none:=hRot i (LinearIsometryEquiv.neg ℝ)
  have ha0(i:S)(j:I i):0≤a i j:=hg.le.trans (hGap i j)
  have hT:=hResponse S I y ell hEll hE hDist u hSupp hEven hParity hMoment a (fun i j=>hg.trans_le (hGap i j))
    hOrtho W hW d hd hdβ hWB e he hDiag
  have hW6: (∑i:S,∑j:S,if i=j then (0:ℝ) else (dist (y i) (y j)^6)⁻¹)=2*W6:=by
    unfold W6 londonWeight orderedPairWeight
    rw [←mul_assoc]
    norm_num
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases h:i=j
    · subst j;simp
    · simp [h]
  dsimp only at hT
  rw [hW6] at hT
  let B:=(C6+ε)*(2*W6)
  have hLower:=actual_london_finite_weighted_coulomb_lower μ I hDim b ζ y s
    (B:=B) hA hR hS hg hSep hζ hInt hWeighted u hOrtho hRot (fun i=>hSupp i none) hSmall a ha0 hGap ha hα hε v hT hBudget
  have hRead:=actual_london_tensor_neutral_coulomb_readout μ I b u hOrtho y s hA hR hS hSep hSmall hSupp v
  rw [add_assoc,←hRead] at hLower
  have hCoeff: -‖v‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)=
      -‖v‖^2*(((1+ε)*B+(1+ε⁻¹)*(2*M^2/R*W6)/(2*g))/(2*α)):=by
    unfold B
    ring
  rw [hCoeff]
  exact hLower

#print axioms actual_london_finite_weighted_C6_lower
end
end LondonLower

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
universe v w
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Actual physical finite neutral London C6 lower on spaces containing any local finite list, with no external local spectral or Fourier/harmonic inputs. Only true product H1 exhaustion and global sector assembly remain. -/
theorem actual_london_real_space_C6_arbitrary_local_span (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(ε:ℝ)(hε:0<ε):
    ∃g:ℝ,0<g ∧ ∀C₀:ℝ,0≤C₀→∃L₀:ℝ,0<L₀ ∧
      ∀(S:Type v)[Fintype S][DecidableEq S],∀(J:S→Type w)[∀s,Fintype (J s)],
      ∀(y:S→E)(s:S→ℝ)(ζ:E→ℝ){A R α θ:ℝ},
      (0≤A)→(1≤R)→(∀i,R≤s i)→(1/2≤α)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      (∀i,L₀≤A*Real.log (s i))→
      (∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)→
      ContDiff ℝ 2 ζ→(∫x,ζ x ∂μ)=1→(∀z,0≤ζ z)→
      (∀z:E,1/2≤‖z‖→ζ z=0)→(∀z w:E,‖z‖=‖w‖→ζ z=ζ w)→
      ∀(W:S→E→ℝ),∀hW:∀i,Measurable (W i),
      ∀hB:∀i x,0≤W i x ∧ W i x≤C₀/(A*Real.log (s i))^2,
      (∀i x,‖x‖≤(A*Real.log (s i))/2→W i x=0)→
      (∀i (T:E≃ₗᵢ[ℝ] E) x,W i (T x)=W i x)→
      ∀(f:(i:S)→J i→LondonAtomicH1Graph μ),(∀i j,f i j∈londonAtomicDirichlet μ (A*Real.log (s i)))→
      let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
      let κ:=12*C*A^2/R^2
      let η:=42*C*A^2/(g*R^2)
      let M:=165888*A^3
      let r:=768*M*R^(-7/2:ℝ)
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ →
      ∃(nE nO:S→ℕ)(u:(i:S)→Option (Fin (nE i) ⊕ Fin (nO i))→LondonAtomicH1Graph μ)
        (a:(i:S)→Fin (nE i) ⊕ Fin (nO i)→ℝ),
      (∀i j,∃c:Option (Fin (nE i) ⊕ Fin (nO i))→ℝ,f i j=∑k,c k•u i k) ∧
      (∀i j,u i j∈londonAtomicDirichlet μ (A*Real.log (s i))) ∧
      (∀i, londonNeutralShellEnergy μ (W i) (u i none)=londonNeutralDirichletInf μ (W i) (A*Real.log (s i))) ∧
      (∀i j k,⟪(u i j).1,(u i k).1⟫_ℝ=if j=k then 1 else 0) ∧
      (∀i j k,londonNeutralBilinear μ (W i) (hW i) ((hB i 0).1.trans (hB i 0).2) (hB i) (u i j) (u i k)-
        londonNeutralDirichletInf μ (W i) (A*Real.log (s i))*⟪(u i j).1,(u i k).1⟫_ℝ=if j=k then j.elim 0 (a i) else 0) ∧
      (∀v:LondonTensorH (fun i=>Fin (nE i) ⊕ Fin (nO i)),
      -‖v‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)≤
        (1-θ)*londonTensorFreeEnergy (fun i=>Fin (nE i) ⊕ Fin (nO i)) a v+
        londonTensorPhysicalCoulombEnergy μ (fun i=>Fin (nE i) ⊕ Fin (nO i)) (fun i t=>(u i t).1) y v):=by
  obtain ⟨γ,hγ,hG⟩:=actual_london_unified_dependent_galerkin μ hDim b
  obtain ⟨L₁,β,hL₁,hβ,hLower⟩:=actual_london_finite_weighted_C6_lower μ hDim b e₀ he₀ ε hε
  refine ⟨γ/2,by positivity,?_⟩
  intro C₀ hC₀
  obtain ⟨L₂,hL₂,hF⟩:=hG C₀ hC₀ β hβ
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro S _ _ J _ y s ζ A R α θ hA hR hS hα hSep hEll hSmall hζC hMass hPos hζS hRad W hW hB hSupp hRot f hf C κ η M r C6 W6 hBudget
  have hζ(z:E)(hz:1≤‖z‖):ζ z=0:=hζS z (by linarith)
  have hInt:Integrable (fun x=>(ζ x)^2) μ:=actual_london_compact_scalar_integrable μ _ (hζC.continuous.pow 2) (R:=1) (fun x hx=>by simp [hζ x hx])
  have hWeighted:=actual_london_real_space_weighted_dipole μ hDim hVolume b ζ hζC hMass hPos hζS hRad y s (fun i=>(zero_lt_one.trans_le hR).trans_le (hS i)) hSep
  let L:=fun i:S=>A*Real.log (s i)
  obtain ⟨nE,nO,u,a,hU,hURot,hParity,hGap,hEnergy,hE,hShell,hMoment,hOrtho,hDiag,hSpan⟩:=
    hF S J L (fun i=>(le_max_right _ _).trans (hEll i)) W hW hB hSupp hRot f hf
  let I:=fun i:S=>Fin (nE i) ⊕ Fin (nO i)
  let g:=γ/2
  let d:=fun i:S=>C₀/(L i)^2
  have hg:0<g:=by unfold g;positivity
  have hα0:0<α:=(by norm_num:0<(1/2:ℝ)).trans_le hα
  have hda:∀i,0≤d i:=fun i=>(hB i 0).1.trans (hB i 0).2
  let e:=fun i=>londonNeutralDirichletInf μ (W i) (L i)
  have hg1(i:S)(j:I i):g≤a i j:=(show g≤γ by unfold g;linarith only [hγ]).trans (hGap i j)
  have hg2(i:S)(j:I i):g≤α*a i j:=by
    have h:=mul_le_mul hα (hGap i j) hγ.le hα0.le
    exact (show g=(1/2:ℝ)*γ by unfold g;ring) ▸ h
  refine ⟨nE,nO,u,a,hSpan,hU,hEnergy,hOrtho,hDiag,?_⟩
  intro v
  exact hLower S I y s ζ hA hR hS hg hα0 hSep (fun i=>(le_max_left _ _).trans (hEll i)) hSmall hζ hInt hWeighted
    u hU hURot hParity (fun i=>(hMoment i).le) a hg1 hg2 hOrtho W hW d hda (fun i=>(hShell i).le) hB e
    (fun i=>(hE i).le) hDiag hBudget v
#print axioms actual_london_real_space_C6_arbitrary_local_span
end
end LondonLower

