import FrohlichActualHighFrequency
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualLTScaledKernel (r:ℝ)(x:PhysSpace)(y:PhysSpace):ℝ:=
  (r⁻¹)^3 * actualLTKernel (r⁻¹ • (y-x))

def actualLTKernelMass:ℝ:=∫ y,actualLTKernel y^2

theorem actual_lt_scaled_cont (r:ℝ)(x:PhysSpace):Continuous (actualLTScaledKernel r x):=
  continuous_const.mul (actual_lt_kernel_cont.comp (continuous_const.smul (continuous_id.sub continuous_const)))

theorem actual_lt_scaled_compact (r:ℝ)(hr:0<r)(x:PhysSpace):HasCompactSupport (actualLTScaledKernel r x):=by
  let K:=(fun z:PhysSpace=>x+r•z) '' tsupport actualLTKernel
  have hK:IsCompact K:=actual_lt_kernel_compact.isCompact.image (continuous_const.add (continuous_const.smul continuous_id))
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  have h:actualLTKernel (r⁻¹ • (y-x))≠0:=fun hz=>hy (by simp [actualLTScaledKernel,hz])
  refine ⟨r⁻¹ • (y-x),subset_tsupport _ h,?_⟩
  change x+r•(r⁻¹•(y-x))=y
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  abel

theorem actual_lt_scaled_sq_integral (r:ℝ)(hr:0<r)(x:PhysSpace):
    (∫ y,actualLTScaledKernel r x y^2)=(r⁻¹)^3*actualLTKernelMass:=by
  have H:=actual_scaled_profile_sq_integral r ((r⁻¹)^3) hr actualLTKernel x
  simp only [scaledShortProfile,Real.norm_eq_abs,sq_abs] at H
  unfold actualLTScaledKernel actualLTKernelMass
  rw [H]
  field_simp [hr.ne']

theorem actual_shift_insert_update (i:κ)(X:κ→PhysSpace)(z:PhysSpace)(r:ℝ):
    X+r•particleProbeInsertion i z=Function.update X i (X i+r•z):=by
  funext j
  rw [Pi.add_apply,Pi.smul_apply,particleProbeInsertion_apply]
  by_cases h:j=i
  · subst j
    simp
  · simp [h,Function.update_of_ne]

theorem actual_average_eq_scaled_marginal (u:(κ→PhysSpace)→E)(i:κ)(r:ℝ)(hr:0<r)
    (x:PhysSpace)(t:{j:κ//j≠i}→PhysSpace):
    actualLTAverage u i r ((splitOne i).symm (x,t))=
    actualOrbitalMarginal i (actualLTScaledKernel r x) u t:=by
  let X:=(splitOne i).symm (x,t)
  let f:=fun z:PhysSpace=>actualLTKernel z • u ((splitOne i).symm (x+r•z,t))
  have hs(y:PhysSpace): actualLTScaledKernel r x y • u ((splitOne i).symm (y,t))=
      (r⁻¹)^3 • f (r⁻¹ • (y-x)):=by
    unfold f actualLTScaledKernel
    rw [←mul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have h:x+(y-x)=y:=by abel
    rw [h]
  change (∫ z,actualLTKernel z • u (X+r•particleProbeInsertion i z))=_
  have hX(z:PhysSpace):X+r•particleProbeInsertion i z=(splitOne i).symm (x+r•z,t):=by
    rw [actual_shift_insert_update,coordinate_update_split]
    simp [X,splitOne_symm_first]
  simp_rw [hX]
  change (∫ z,f z)=(∫ y,actualLTScaledKernel r x y • u ((splitOne i).symm (y,t)))
  simp_rw [hs,integral_smul]
  rw [integral_sub_right_eq_self (μ:=volume) (fun y:PhysSpace=>f (r⁻¹•y)) x]
  have h:=Measure.integral_comp_smul_of_nonneg (μ:=volume) f r⁻¹ (hR:=inv_nonneg.mpr hr.le)
  have hdim:Module.finrank ℝ PhysSpace=3:=by simp [PhysSpace]
  rw [hdim,inv_pow,inv_inv] at h
  rw [h,smul_smul]
  have hc:(r⁻¹)^3*r^3=1:=by field_simp [hr.ne']
  rw [hc,one_smul]

variable {S:Type*}[Fintype S]

theorem actual_scaled_pauli_bound {n q:ℕ}(labels:S→κ→Fin q)
    (u:(κ→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n))
    (hu:Continuous u)(hc:HasCompactSupport u)(hf:MixedSpeciesFermionic labels u)
    (hn:∫ X,‖u X‖^2 ∂particleVolume κ=1)(r:ℝ)(hr:0<r)(x:PhysSpace):
    (∑ i:κ,∫ t,‖actualLTAverage u i r ((splitOne i).symm (x,t))‖^2 ∂particleVolume {j:κ//j≠i})
        ≤ (q:ℝ)*actualLTKernelMass*(r⁻¹)^3:=by
  simp_rw [actual_average_eq_scaled_marginal u _ r hr x]
  have hM:0<∫ y,actualLTScaledKernel r x y^2:=by
    rw [actual_lt_scaled_sq_integral r hr x]
    exact mul_pos (by positivity) actual_lt_kernel_sq_pos
  have H:=actual_mixed_spin_orbital_bound labels u _ (actual_lt_scaled_cont r x)
    (actual_lt_scaled_compact r hr x) hM hu hc hf
  rw [hn,mul_one,actual_lt_scaled_sq_integral r hr x] at H
  exact H.trans_eq (by ring)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_lt_scaled_sq_integral
#print axioms NeutralFrohlichFock.actual_average_eq_scaled_marginal
#print axioms NeutralFrohlichFock.actual_scaled_pauli_bound
