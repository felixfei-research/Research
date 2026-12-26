import LondonActualFiniteTensorDipoleBlocks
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

def londonTensorFreeEnergy (a:(s:S)→I s→ℝ)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):ℝ:=
  ∑c:((s:S)→Option (I s)),(∑s:S,(c s).elim 0 (a s))*(v c)^2

lemma london_tensor_excited_gap (a:(s:S)→I s→ℝ){g:ℝ}(hg:0<g)(hGap:∀s i,g≤a s i)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    g*(∑s:S,‖londonTensorExcited I s v‖^2)≤londonTensorFreeEnergy I a v:=by
  unfold londonTensorFreeEnergy
  simp_rw [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  have H(s:S):(∑c:((s:S)→Option (I s)),(londonTensorExcited I s v c)^2)=
        ∑c:((s:S)→Option (I s)),londonExcMask (c s)*(v c)^2:=by
    apply Finset.sum_congr rfl;intro c _
    change (londonExcMask (c s)*v c)^2=_
    unfold londonExcMask
    split <;> simp
  simp_rw [H]
  rw [Finset.sum_comm]
  -- orient only the outer site sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro c _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum;intro s _
  change g*(londonExcMask (c s)*v c^2)≤(c s).elim 0 (a s)*v c^2
  cases hs:c s with
  | none=>simp [londonExcMask]
  | some i=>
    simp only [hs,londonExcMask,Option.some_ne_none,if_false,one_mul,Option.elim_some]
    exact mul_le_mul_of_nonneg_right (hGap s i) (sq_nonneg _)

/-- Full critical nonpair estimate in genuine physical finite neutral
Galerkin coefficients. All ten earlier local tensor-block hypotheses
are now constructed, including parity from actual even ground orbitals.
The free excitation is the actual diagonal local energy with a gap.
Only the explicitly named classical weighted Fourier geometry remains. -/
theorem actual_london_physical_finite_nonpair (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hAnalytic:LondonPhysicalDipoleInputs μ (fun x k=>⟪b k,x⟫_ℝ) ζ y s)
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
  exact actual_london_neutral_physical_dipole_remainder μ hDim _ ζ y s hA hR hS hg hSep hζ hInt hAnalytic
    P Q X v hBlocks (london_tensor_excited_gap I a hg hGap v)

#print axioms actual_london_physical_finite_nonpair
end
end LondonLower
