import LondonActualSeparatedDipolePair
import LondonActualLocalCoordinateDipole
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

def londonDipoleDirection (b:OrthonormalBasis (Fin 3) ℝ E)(p:S×Fin 3→ℝ)(i:S):E:=∑k,p (i,k) • b k

lemma london_dipole_direction_coord (b:OrthonormalBasis (Fin 3) ℝ E)(p:S×Fin 3→ℝ)(i:S)(k:Fin 3):
    ⟪b k,londonDipoleDirection b p i⟫_ℝ=p (i,k):=by
  unfold londonDipoleDirection
  rw [inner_sum]
  simp only [real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  simp [mul_ite]

lemma london_dipole_direction_norm (b:OrthonormalBasis (Fin 3) ℝ E)(p:S×Fin 3→ℝ)(i:S):
    ‖londonDipoleDirection b p i‖^2=∑k,(p (i,k))^2:=by
  let d:=londonDipoleDirection b p i
  have H:(∑k:Fin 3,⟪b k,d⟫_ℝ*⟪b k,d⟫_ℝ)=⟪d,d⟫_ℝ:=by
    simpa only [real_inner_comm d (b _)] using b.sum_inner_mul_inner d d
  rw [←real_inner_self_eq_norm_sq,←H]
  simp [d,london_dipole_direction_coord,pow_two]

lemma london_negative_mixed2_angular (a x z:E)(ha:0<‖a‖):
    -londonCoulombMixed2 x z (-a)=(‖a‖^3)⁻¹*londonDipoleAngular (‖a‖⁻¹•a) x z:=by
  have h5:(‖a‖^2:ℝ)^(-5/2:ℝ)=(‖a‖^5)⁻¹:=by rw [actual_london_normsq_rpow];norm_num [Real.rpow_neg ha.le]
  have h3:(‖a‖^2:ℝ)^(-3/2:ℝ)=(‖a‖^3)⁻¹:=by rw [actual_london_normsq_rpow];norm_num [Real.rpow_neg ha.le]
  unfold londonCoulombMixed2 londonDipoleAngular
  rw [norm_neg,h5,h3]
  simp only [inner_neg_left,real_inner_smul_left]
  rw [real_inner_comm z x]
  field_simp [ha.ne']
  <;>ring

/-- The actual Coulomb pair of Cartesian dipole vectors evaluates to the
exact previously used off-site weighted Hessian block. -/
theorem actual_london_real_dipole_site_pair (b:OrthonormalBasis (Fin 3) ℝ E)(y:S→E)(p:S×Fin 3→ℝ)
    (i j:S)(hij:i≠j)(hSep:0<dist (y i) (y j)):
    -londonCoulombMixed2 (londonDipoleDirection b p i) (londonDipoleDirection b p j) (y j-y i)=
      londonHessianSitePair (fun x k=>⟪b k,x⟫_ℝ) y p i j:=by
  let a:=y i-y j
  let d:=londonDipoleDirection b p
  let ell:=fun i:S=>‖d i‖
  have ha:0<‖a‖:=by simpa [a,dist_eq_norm] using hSep
  have H:=actual_london_local_dipole_cartesian b y ell i j hij hSep (d i) (d j) le_rfl le_rfl
  unfold londonPhysicalTruncatedDipole londonLocalCoordinate at H
  simp only [if_pos (le_refl (‖d i‖)),if_pos (le_refl (‖d j‖))] at H
  have H':londonHessianSitePair (fun x k=>⟪b k,x⟫_ℝ) y p i j=
      (‖a‖^3)⁻¹*londonDipoleAngular (‖a‖⁻¹•a) (d i) (d j):=by
    unfold londonHessianSitePair
    simpa [ell,d,london_dipole_direction_coord,a] using H
  rw [H',show y j-y i= -a by unfold a;abel]
  exact london_negative_mixed2_angular a _ _ ha

#print axioms actual_london_real_dipole_site_pair
end
end LondonLower
