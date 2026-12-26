import LondonActualPhysicalDipolePairKernel
import LondonActualOddGalerkinModes
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonLocalCoordinate (b:OrthonormalBasis (Fin 3) ℝ E)(ell:S→ℝ)(a:S×Fin 3)(x:E):ℝ:=
  if ‖x‖≤ell a.1 then ⟪b a.2,x⟫_ℝ else 0

lemma london_local_coordinate_measurable (b:OrthonormalBasis (Fin 3) ℝ E)(ell:S→ℝ)(a:S×Fin 3):
    Measurable (londonLocalCoordinate b ell a):=by
  unfold londonLocalCoordinate
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (continuous_const.inner continuous_id).measurable measurable_const

lemma london_local_coordinate_bound (b:OrthonormalBasis (Fin 3) ℝ E)(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (a:S×Fin 3)(x:E):
    |londonLocalCoordinate b ell a x|≤ell a.1:=by
  unfold londonLocalCoordinate
  split
  · rename_i h
    have H:=abs_real_inner_le_norm (b a.2) x
    rw [b.orthonormal.norm_eq_one,one_mul] at H
    exact H.trans h
  · simpa using hEll a.1

lemma london_local_coordinate_odd (b:OrthonormalBasis (Fin 3) ℝ E)(ell:S→ℝ)(a:S×Fin 3)(x:E):
    londonLocalCoordinate b ell a (-x)= -londonLocalCoordinate b ell a x:=by
  unfold londonLocalCoordinate
  rw [norm_neg]
  split <;> simp

/-- Actual clipped coordinate applied to the even local ground has
zero pairing against every even physical orbital. -/
theorem actual_london_local_dipole_even_vanish (b:OrthonormalBasis (Fin 3) ℝ E)(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (a:S×Fin 3)(u v:LondonAtomicH1Graph μ)
    (hu:londonAtomicReflection μ u=u)(hv:londonAtomicReflection μ v=v):
    ⟪londonBoundedScalarL2 μ (londonLocalCoordinate b ell a)
      (london_local_coordinate_measurable b ell a) (hEll _) (london_local_coordinate_bound b ell hEll a) u.1,v.1⟫_ℝ=0:=by
  let χ:=londonLocalCoordinate b ell a
  let F:=fun x:E=>χ x*u.1 x*v.1 x
  let U:=londonBoundedScalarL2 μ χ (london_local_coordinate_measurable b ell a) (hEll _) (london_local_coordinate_bound b ell hEll a) u.1
  have hU:(fun x:E=>U x*v.1 x)=ᶠ[ae μ] F:=by
    filter_upwards [(london_bounded_scalar_multiplier_memLp μ χ (london_local_coordinate_measurable b ell a) (hEll _) (london_local_coordinate_bound b ell hEll a) u.1).coeFn_toLp] with x hx
    change U x=_ at hx
    simp only [F,hx,smul_eq_mul]
  change ⟪U,v.1⟫_ℝ=0
  rw [←london_l2_mass_pairing,integral_congr_ae hU]
  have hE:u.1= (londonAtomicReflection μ u).1:=congrArg Prod.fst hu.symm
  have hV:v.1= (londonAtomicReflection μ v).1:=congrArg Prod.fst hv.symm
  have huu:= (london_atomic_reflect_ae μ u).1
  have hvv:= (london_atomic_reflect_ae μ v).1
  rw [hu] at huu
  rw [hv] at hvv
  let N:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  have hN:=london_orthogonal_haar_preserves μ N
  have hM:=hN.integral_comp N.toHomeomorph.measurableEmbedding F
  change (∫x:E,F (-x) ∂μ)=∫x:E,F x ∂μ at hM
  have H:(fun x:E=>F (-x))=ᶠ[ae μ] fun x=> -F x:=by
    filter_upwards [huu,hvv] with x h1 h2
    unfold F χ
    rw [london_local_coordinate_odd,←h1,←h2]
    ring
  rw [integral_congr_ae H,integral_neg] at hM
  linarith

/-- On the prescribed physical supports, the truncated Cartesian
interaction is precisely the oriented dipole Taylor term. -/
theorem actual_london_local_dipole_cartesian (b:OrthonormalBasis (Fin 3) ℝ E)(y:S→E)(ell:S→ℝ)
    (s t:S)(hst:s≠t)(hSep:0<dist (y s) (y t))(x z:E)(hx:‖x‖≤ell s)(hz:‖z‖≤ell t):
    londonPhysicalTruncatedDipole (londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y)
       (londonLocalCoordinate b ell) s t (x,z)=
      (‖y s-y t‖^3)⁻¹*londonDipoleAngular (‖y s-y t‖⁻¹•(y s-y t)) x z:=by
  let a:=y s-y t
  have ha:0<‖a‖:=by simpa [a,dist_eq_norm] using hSep
  unfold londonPhysicalTruncatedDipole londonHessianTensor londonLocalCoordinate londonDipoleAngular
  simp only [if_neg hst,if_pos hx,if_pos hz,←inner_sub_right,dist_eq_norm]
  change (∑k:Fin 3,∑l:Fin 3,⟪b k,x⟫_ℝ*((if k=l then 1 else 0)/‖a‖^3-
    3*⟪b k,a⟫_ℝ*⟪b l,a⟫_ℝ/‖a‖^5)*⟪b l,z⟫_ℝ)=_
  have hD(k l:Fin 3):⟪b k,x⟫_ℝ*((if k=l then 1 else 0)/‖a‖^3-
    3*⟪b k,a⟫_ℝ*⟪b l,a⟫_ℝ/‖a‖^5)*⟪b l,z⟫_ℝ=
    (‖a‖^3)⁻¹*(if k=l then ⟪b k,x⟫_ℝ*⟪b k,z⟫_ℝ else 0)-
      (3/‖a‖^5)*(⟪b k,x⟫_ℝ*⟪b k,a⟫_ℝ)*(⟪b l,a⟫_ℝ*⟪b l,z⟫_ℝ):=by
    by_cases h:k=l
    · subst l
      simp
      ring
    · simp [h]
      ring
  simp_rw [hD,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hBasis(u v:E):(∑k:Fin 3,⟪b k,u⟫_ℝ*⟪b k,v⟫_ℝ)=⟪u,v⟫_ℝ:=by
    conv_lhs => enter [2,k]; rw [real_inner_comm u (b k)]
    exact b.sum_inner_mul_inner u v
  rw [←Finset.sum_mul,←Finset.mul_sum,hBasis,hBasis,hBasis]
  change (‖a‖^3)⁻¹*⟪x,z⟫_ℝ-(3/‖a‖^5*⟪x,a⟫_ℝ)*⟪a,z⟫_ℝ=
    (‖a‖^3)⁻¹*(⟪x,z⟫_ℝ-3*⟪‖a‖⁻¹•a,x⟫_ℝ*⟪‖a‖⁻¹•a,z⟫_ℝ)
  simp only [real_inner_smul_left]
  rw [real_inner_comm x a]
  field_simp [ha.ne']
  <;> ring

/-- Small, dimension-independent bound on the *actual* dipole matrix
with adaptive logarithmic cutoffs. The physical Fourier two-blob
inputs remain as explicit earlier classical analytic interfaces. -/
theorem actual_london_geometric_dipole_mode_kernel (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hAnalytic:LondonPhysicalDipoleInputs μ (fun x k=>⟪b k,x⟫_ℝ) ζ y s)
    (home:ι→S)(u:S→Option ι→Lp ℝ 2 μ)
    (hOrtho:∀s t z,⟪u s t,u s z⟫_ℝ=if t=z then 1 else 0):
    let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
    let χ:=londonLocalCoordinate b (fun i=>A*Real.log (s i))
    let K:=londonPhysicalModePairK μ home (fun s i x=>u s i x) (londonPhysicalTruncatedDipole T χ)
    (∀i j,K i j=K j i) ∧ (∀p q,
      |tensorPair K p q|≤(12*(256*Real.pi*(∫x,(ζ x)^2 ∂μ))*A^2/R^2)*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q)):=by
  intro T χ K
  let ell:=fun i=>A*Real.log (s i)
  let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
  have hs:∀i,0<s i:=fun i=>(show 0<R by linarith).trans_le (hS i)
  have hEll:∀i,0≤ell i:=fun i=>(actual_london_log_dipole_small hA hR (hS i)).1
  have hC:0≤C:=by unfold C;have H:=integral_nonneg (fun x=>sq_nonneg (ζ x)) (μ:=μ);positivity
  have H:=actual_london_physical_dipole_kernel_bound μ home u hOrtho χ
    (london_local_coordinate_measurable b ell) ell hEll (london_local_coordinate_bound b ell hEll)
    (fun i=>(s i^3)⁻¹) (fun i=>inv_nonneg.mpr (pow_nonneg (hs i).le _))
    (show 0≤4*A^2/R^2 by positivity)
    (fun i=>(actual_london_log_dipole_small hA hR (hS i)).2) hC T
    (fun i j h=>by simp [T,londonHessianTensor,h])
    (actual_london_hessian_symm _ _)
    (fun p q=>actual_london_physical_weighted_dipole μ hDim _ ζ y s hs hSep hζ hInt hAnalytic p q)
  refine ⟨H.1,fun p q=>(H.2 p q).trans_eq ?_⟩
  unfold C
  ring

#print axioms actual_london_local_dipole_even_vanish
#print axioms actual_london_local_dipole_cartesian
#print axioms actual_london_geometric_dipole_mode_kernel
end
end LondonLower
