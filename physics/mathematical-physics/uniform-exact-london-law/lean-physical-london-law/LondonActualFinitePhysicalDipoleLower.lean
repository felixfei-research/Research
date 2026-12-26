import LondonActualTensorCreationReadout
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

def londonTensorPhysicalDipoleEnergy
    (u:(s:S)→Option (I s)→Lp ℝ 2 μ)(T:S×Fin 3→S×Fin 3→ℝ)(χ:S×Fin 3→E→ℝ)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):ℝ:=
  (1/2:ℝ)*(∑a:S×Fin 3,∑b:S×Fin 3,T a b*
    (∫x:S→E,χ a (x a.1)*χ b (x b.1)*(londonTensorProductWave μ (fun s=>Option (I s)) u v x)^2 ∂Measure.pi (fun _:S=>μ)))

lemma london_tensor_dipole_energy_operator
    (u:(s:S)→Option (I s)→Lp ℝ 2 μ)(hOrtho:∀s i j,⟪u s i,u s j⟫_ℝ=if i=j then 1 else 0)
    (T:S×Fin 3→S×Fin 3→ℝ)(hZero:∀a b:S×Fin 3,a.1=b.1→T a b=0)
    (χ:S×Fin 3→E→ℝ)(hχ:∀a,Measurable (χ a))(ell:S→ℝ)(hEll:∀s,0≤ell s)(hB:∀a x,|χ a x|≤ell a.1)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let D:=fun a:S×Fin 3=>londonPhysicalCoordinateMatrix μ (u a.1) (χ a) (hχ a) (hEll a.1) (hB a)
    let X:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (D a)
    londonTensorPhysicalDipoleEnergy μ I u T χ v=(1/2:ℝ)*(∑a,∑b,T a b*⟪v,X a (X b v)⟫_ℝ):=by
  intro D X
  unfold londonTensorPhysicalDipoleEnergy
  congr 1
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  by_cases hab:a.1=b.1
  · simp [hZero a b hab]
  · rw [(actual_london_tensor_physical_coordinate_expectation μ (fun s=>Option (I s)) u hOrtho a.1 b.1 hab (χ a) (χ b)
      (hχ a) (hχ b) (hEll a.1) (hEll b.1) (hB a) (hB b) v).2]

/-- Actual finite physical neutral dipole lower bound: combines the
hard-core Fock square completion with the full physical nonpair
interaction, no provided K norm or P/Q/X operator hypothesis.
The energy is literal product-measure coordinate multiplication.
Only local form diagonalization/gap and the explicitly named geometry
inputs from earlier physical modules remain. -/
theorem actual_london_finite_physical_dipole_lower (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g α:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hAnalytic:LondonPhysicalDipoleInputs μ (fun x k=>⟪b k,x⟫_ℝ) ζ y s)
    (u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (hOrtho:∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)
    (hEven:∀s,londonAtomicReflection μ (u s none)=u s none)
    (a:(s:S)→I s→ℝ)(ha0:∀s i,0≤a s i)(hGap:∀s i,g≤a s i)(ha:∀s i,g≤α*a s i)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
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
    (1+(κ/(2*g))^2)*α≤1-η →
      -‖v‖^2*(1/2:ℝ)*(∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j)^2/(α*a i.1 i.2+α*a j.1 j.2))≤
        londonTensorFreeEnergy I a v+londonTensorPhysicalDipoleEnergy μ I (fun s t=>(u s t).1) T χ v:=by
  intro C κ η ell hEll χ D T K hBudget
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
  have hF:=actual_london_tensor_fock_energy I a v
  have hPair:=actual_london_finite_site_neutral_lower home F (fun i=>a i.1 i.2) K hg hκ
    (fun i=>ha0 _ _) (fun i=>ha _ _) hBudget hK.2.1 hK.1 hNorm
  change euclidSq F=‖v‖^2 ∧ londonSiteFreeEnergy home F (fun i=>a i.1 i.2)=londonTensorFreeEnergy I a v at hF
  rw [hF.1,hF.2] at hPair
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
  have H:-(η*londonTensorFreeEnergy I a v)≤londonTensorPhysicalDipoleEnergy μ I (fun s t=>(u s t).1) T χ v-londonSitePairEnergy home F K:=
    (abs_le.mp hNon).1
  nlinarith only [H,hPair]

#print axioms actual_london_finite_physical_dipole_lower
end
end LondonLower
