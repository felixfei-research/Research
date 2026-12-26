import NeutralFrohlichActualDirectionalIBP
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Actual 3D one-centre Hardy via nonsingular regularized radial
flux and Haar translation integration of directional derivatives.
This derives the constant 4 using the true radial contraction
of the Hilbert-valued gradient, not the full coordinate trace
norm. The singular limit is separate. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology BigOperators RealInnerProductSpace
set_option maxHeartbeats 1200000
namespace NeutralFrohlichGram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def physBasis : OrthonormalBasis (Fin 3) ℝ PhysSpace := EuclideanSpace.basisFun (Fin 3) ℝ

def regularizedInverse (ε : ℝ) (a x : PhysSpace) : ℝ := (ε+‖x-a‖^2)⁻¹

def centerFlux (ε : ℝ) (a : PhysSpace) (u : PhysSpace → E) (i : Fin 3) (x : PhysSpace) : ℝ :=
  regularizedInverse ε a x * ⟪physBasis i,x-a⟫ * physicalMassDensity u x

theorem regularizedInverse_pos (ε : ℝ) (hε : 0<ε) (a x : PhysSpace) :
    0<regularizedInverse ε a x := inv_pos.mpr (by positivity)

theorem regularizedInverse_contDiff (ε : ℝ) (hε : 0<ε) (a : PhysSpace) :
    ContDiff ℝ 1 (regularizedInverse ε a) := by
  have hn := (contDiff_id.sub contDiff_const : ContDiff ℝ 1 (fun x : PhysSpace => x-a)).norm_sq ℝ
  exact (contDiff_const.add hn).inv (fun x => by positivity)

theorem centerFlux_contDiff (ε : ℝ) (hε : 0<ε) (a : PhysSpace) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (i : Fin 3) : ContDiff ℝ 1 (centerFlux ε a u i) := by
  have hcoord : ContDiff ℝ 1 (fun x : PhysSpace => ⟪physBasis i,x-a⟫) :=
    (innerSL ℝ (physBasis i)).contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((regularizedInverse_contDiff ε hε a).mul hcoord).mul (hu.norm_sq ℝ)

omit [InnerProductSpace ℝ E] in
theorem centerFlux_hasCompactSupport (ε : ℝ) (a : PhysSpace) (u : PhysSpace → E)
    (hc : HasCompactSupport u) (i : Fin 3) :
    HasCompactSupport (centerFlux ε a u i) := (physical_mass_compactSupport u hc).mul_left

theorem centerFlux_directional_formula (ε : ℝ) (hε : 0<ε) (a : PhysSpace)
    (u : PhysSpace → E) (hu : ContDiff ℝ 1 u) (i : Fin 3) (x : PhysSpace) :
    fderiv ℝ (centerFlux ε a u i) x (physBasis i) =
      regularizedInverse ε a x * physicalMassDensity u x
      -2*(regularizedInverse ε a x)^2*⟪physBasis i,x-a⟫^2*physicalMassDensity u x
      +2*regularizedInverse ε a x*⟪physBasis i,x-a⟫*
        ⟪u x,fderiv ℝ u x (physBasis i)⟫ := by
  let b := physBasis i
  have hp : HasDerivAt (fun t : ℝ => x+t • b) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add x
  have hp' := hp.sub_const a
  have hn := hp'.norm_sq
  have hr : HasDerivAt (fun t : ℝ => ε+‖x+t • b-a‖^2) (2*⟪x-a,b⟫) 0 := by
    simpa using hn.const_add ε
  have hi := hr.inv (show ε+‖x+0 • b-a‖^2≠0 by positivity)
  have hq : HasDerivAt (fun t : ℝ => regularizedInverse ε a (x+t • b))
      (-2*(regularizedInverse ε a x)^2*⟪b,x-a⟫) 0 := by
    convert hi using 1
    simp [regularizedInverse,real_inner_comm,inv_pow]
    ring
  have hco := (innerSL ℝ b).hasFDerivAt.comp_hasDerivAt 0 hp'
  have hunit : ⟪b,b⟫ = 1 := by
    simpa [b] using physBasis.orthonormal.inner_eq_one i
  have hcoord : HasDerivAt (fun t : ℝ => ⟪b,x+t • b-a⟫) 1 0 := by
    simp [hunit] at hco ⊢
    exact hco
  have hU0 : HasFDerivAt u (fderiv ℝ u x) (x+(0:ℝ) • b) := by
    simpa only [zero_smul,add_zero] using (hu.differentiable (by norm_num) x).hasFDerivAt
  have hU := hU0.comp_hasDerivAt (0:ℝ) hp
  have huNorm : HasDerivAt (fun t : ℝ => physicalMassDensity u (x+t • b))
      (2*⟪u x,fderiv ℝ u x b⟫) 0 := by
    simpa [physicalMassDensity] using hU.norm_sq
  have hflux := (hq.mul hcoord).mul huNorm
  have hF0 : HasFDerivAt (centerFlux ε a u i) (fderiv ℝ (centerFlux ε a u i) x) (x+(0:ℝ) • b) := by
    simpa only [zero_smul,add_zero] using ((centerFlux_contDiff ε hε a u hu i).differentiable (by norm_num) x).hasFDerivAt
  have hflux' := hF0.comp_hasDerivAt (0:ℝ) hp
  have heq := hflux'.deriv.symm.trans hflux.deriv
  simp only [Pi.mul_apply,zero_smul,add_zero] at heq
  dsimp only [b] at heq
  change fderiv ℝ (centerFlux ε a u i) x (physBasis i) = _
  rw [heq]
  ring

theorem physBasis_sum_inner_sq (v : PhysSpace) :
    ∑ i,⟪physBasis i,v⟫^2 = ‖v‖^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using physBasis.sum_sq_norm_inner_right v

theorem physBasis_inner_contraction (u : E) (D : PhysSpace →L[ℝ] E) (v : PhysSpace) :
    ∑ i,⟪physBasis i,v⟫*⟪u,D (physBasis i)⟫ = ⟪u,D v⟫ := by
  have h := congr_arg ((innerSL ℝ u).comp D) (physBasis.sum_repr' v)
  simpa [map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply] using h

def centerDivergence (ε : ℝ) (a : PhysSpace) (u : PhysSpace→E) (x : PhysSpace) : ℝ :=
  ∑ i,fderiv ℝ (centerFlux ε a u i) x (physBasis i)

theorem centerDivergence_formula (ε : ℝ) (hε : 0<ε) (a : PhysSpace)
    (u : PhysSpace→E) (hu : ContDiff ℝ 1 u) (x : PhysSpace) :
    centerDivergence ε a u x =
      (3*regularizedInverse ε a x-2*(regularizedInverse ε a x)^2*‖x-a‖^2)*
        physicalMassDensity u x +
        2*regularizedInverse ε a x*⟪u x,fderiv ℝ u x (x-a)⟫ := by
  unfold centerDivergence
  simp_rw [centerFlux_directional_formula ε hε a u hu]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  simp_rw [show ∀ i : Fin 3,2*(regularizedInverse ε a x)^2*⟪physBasis i,x-a⟫^2*physicalMassDensity u x =
    (2*(regularizedInverse ε a x)^2*physicalMassDensity u x)*⟪physBasis i,x-a⟫^2 from fun _ => by ring,
    show ∀ i : Fin 3,2*regularizedInverse ε a x*⟪physBasis i,x-a⟫*⟪u x,fderiv ℝ u x (physBasis i)⟫ =
      (2*regularizedInverse ε a x)*(⟪physBasis i,x-a⟫*⟪u x,fderiv ℝ u x (physBasis i)⟫) from fun _ => by ring]
  rw [←Finset.mul_sum,←Finset.mul_sum,physBasis_sum_inner_sq,physBasis_inner_contraction]
  ring

theorem centerDivergence_integrable_zero (ε : ℝ) (hε : 0<ε) (a : PhysSpace)
    (u : PhysSpace→E) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (centerDivergence ε a u) volume ∧ (∫ x,centerDivergence ε a u x)=0 := by
  have hi (i : Fin 3) : Integrable (fun x => fderiv ℝ (centerFlux ε a u i) x (physBasis i)) volume :=
    (((contDiff_one_iff_fderiv.mp (centerFlux_contDiff ε hε a u hu i)).2).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((centerFlux_hasCompactSupport ε a u hc i).fderiv_apply ℝ (physBasis i))
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  unfold centerDivergence
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [actual_directional_integral_zero _ (centerFlux_contDiff ε hε a u hu _) (centerFlux_hasCompactSupport ε a u hc _)]
  simp

theorem regularized_inverse_times_distance_square (ε : ℝ) (hε : 0<ε) (a x : PhysSpace) :
    regularizedInverse ε a x * ‖x-a‖^2 ≤ 1 := by
  unfold regularizedInverse
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (show 0<ε+‖x-a‖^2 by positivity)).2
  linarith

theorem actual_regularized_Hardy_pointwise (ε : ℝ) (hε : 0<ε) (a : PhysSpace)
    (u : PhysSpace→E) (hu : ContDiff ℝ 1 u) (x : PhysSpace) :
    (1/2:ℝ)*regularizedInverse ε a x*physicalMassDensity u x ≤
      centerDivergence ε a u x+2*physicalKineticDensity u x := by
  let q := regularizedInverse ε a x
  let r := ‖x-a‖
  let z := ‖u x‖
  let d := ‖fderiv ℝ u x‖
  have hq : 0<q := regularizedInverse_pos ε hε a x
  have hqr := regularized_inverse_times_distance_square ε hε a x
  change q*r^2≤1 at hqr
  have hz : 0≤z := norm_nonneg _
  have hr : 0≤r := norm_nonneg _
  have hd : 0≤d := norm_nonneg _
  have hh := (abs_real_inner_le_norm (u x) ((fderiv ℝ u x) (x-a))).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm (x-a)) hz)
  have hl : -(z*(d*r)) ≤ ⟪u x,fderiv ℝ u x (x-a)⟫ := by
    have hh' := (abs_le.mp hh).1
    exact hh'
  have hC := mul_le_mul_of_nonneg_left hl (show 0≤2*q by positivity)
  have hy0 := mul_nonneg (show 0≤q/2 by positivity) (sq_nonneg (z-2*r*d))
  have hy1 := mul_le_mul_of_nonneg_right hqr (sq_nonneg d)
  have hy : 2*q*z*r*d ≤ (1/2:ℝ)*q*z^2+2*d^2 := by nlinarith only [hy0,hy1]
  have hD0 := mul_le_mul_of_nonneg_right hqr (show 0≤2*q*z^2 by positivity)
  rw [centerDivergence_formula ε hε a u hu]
  change (1/2:ℝ)*q*z^2 ≤ (3*q-2*q^2*r^2)*z^2+2*q*⟪u x,fderiv ℝ u x (x-a)⟫+2*d^2
  nlinarith only [hy,hC,hD0]

theorem actual_regularized_Hardy_bound (ε : ℝ) (hε : 0<ε) (a : PhysSpace)
    (u : PhysSpace→E) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun x => regularizedInverse ε a x *physicalMassDensity u x) volume ∧
    (∫ x,regularizedInverse ε a x*physicalMassDensity u x) ≤ 4*(∫ x,physicalKineticDensity u x) := by
  have hI : Integrable (fun x => regularizedInverse ε a x*physicalMassDensity u x) volume :=
    ((regularizedInverse_contDiff ε hε a).continuous.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (physical_mass_compactSupport u hc).mul_left
  have hD := centerDivergence_integrable_zero ε hε a u hu hc
  have hK := physical_kinetic_integrable u hu hc
  have h := integral_mono (hI.const_mul (1/2:ℝ)) (hD.1.add (hK.const_mul 2)) (fun x => by
    simpa only [Pi.add_apply,mul_assoc] using actual_regularized_Hardy_pointwise ε hε a u hu x)
  change (∫ x,(1/2:ℝ)*(regularizedInverse ε a x*physicalMassDensity u x)) ≤
    (∫ x,centerDivergence ε a u x+2*physicalKineticDensity u x) at h
  rw [integral_const_mul,integral_add hD.1 (hK.const_mul 2),hD.2,zero_add,integral_const_mul] at h
  exact ⟨hI,by linarith⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.centerFlux_directional_formula
#print axioms NeutralFrohlichGram.physBasis_sum_inner_sq
#print axioms NeutralFrohlichGram.physBasis_inner_contraction
#print axioms NeutralFrohlichGram.centerDivergence_formula
#print axioms NeutralFrohlichGram.centerDivergence_integrable_zero
#print axioms NeutralFrohlichGram.actual_regularized_Hardy_pointwise
#print axioms NeutralFrohlichGram.actual_regularized_Hardy_bound
