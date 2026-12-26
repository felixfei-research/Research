import NativeFockR96

/-! Exact scalar cross-particle IBP. On the active short support the
other-particle long profile is the bare inverse-square field, and
the smooth compact replacement agrees with it. The other-particle
motion is absent in the active electronic derivative. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem actual_long_exterior_bare (r:ℝ)(hr:0<r)(a y:PhysSpace)(hy:r≤‖y-a‖):
    scaledShortProfile r ((r⁻¹)^2) fixedRadialLong a y = physicalCoulombField a y := by
  have H:1≤‖y-a‖^2/r^2:=(le_div_iff₀ (pow_pos hr _)).2 (by simpa using pow_le_pow_left₀ hr.le hy 2)
  have ht:cutoffB<‖y-a‖^2/r^2:=by unfold cutoffB;linarith
  rw [actual_scaled_L_literal r hr a y,actual_unit_cutoff_right _ ht.le,
    cutoff_deriv_zero_on_open_tail _ _ 0 (fun t ht=>actual_unit_cutoff_right _ ht.le) ht]
  simp [physicalCoulombField,coulombPrefactor]

theorem short_actual_support (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)
    (i:ι)(l:Fin 3)(y:PhysSpace)(hy:y∉ball (X i) (physicalRadius c0 α i X)):
    shortHActual c0 α i l X y=0 ∧ shortDActual c0 α i l X y=0 ∧ shortSActual c0 α i X y=0 := by
  have hR:0<physicalRadius c0 α i X:=actual_short_frame_radius_pos X hx c0 α hc0 hα i
  exact ⟨actual_scaled_profile_support _ _ hR _ (unit_radial_H_exterior_zero _ actual_unit_cutoff_properties.2.2.1 l) _ _ hy,
    actual_scaled_profile_support _ _ hR _ (unit_radial_D_exterior_zero _ actual_unit_cutoff_properties.2.2.1 l) _ _ hy,
    actual_scaled_profile_support _ _ hR _ (unit_radial_short_exterior_zero _ actual_unit_cutoff_properties.2.2.1) _ _ hy⟩

theorem actual_cross_long_replacement (δ S c0 α:ℝ)(hδ:0<δ)(hS:0<S)(hc0:0<c0)(hα:0<α)
    (X:ι→PhysSpace)(hx:Function.Injective X)(i j:ι)(hij:i≠j)
    (hsep:4*δ≤dist (X i) (X j))(hwin:‖X i‖+globalRadius c0 α≤S/4)
    (y:PhysSpace)(hy:y∈ball (X i) (physicalRadius c0 α i X)):
    regularizedExteriorCoulomb δ (y-X j)*fieldWindow S y=fixedEll X c0 α j y := by
  have hRi:physicalRadius c0 α i X≤dist (X i) (X j)/4 := by
    unfold physicalRadius localRadius
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (actual_nearest_le_pair X i j hij.symm) (by norm_num))
  have hRj:physicalRadius c0 α j X≤dist (X i) (X j)/4 := by
    unfold physicalRadius localRadius
    rw [dist_comm (X i) (X j)]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (actual_nearest_le_pair X j i hij) (by norm_num))
  have hy':‖y-X i‖<physicalRadius c0 α i X:=by simpa [mem_ball,dist_eq_norm] using hy
  have htri:=dist_triangle (X i) y (X j)
  rw [dist_comm (X i) y,dist_eq_norm y (X i),dist_eq_norm y (X j)] at htri
  have hd:δ≤‖y-X j‖:=by linarith only [htri,hy',hRi,hsep,hδ]
  have hj:physicalRadius c0 α j X≤‖y-X j‖:=by linarith only [htri,hy',hRi,hRj,dist_nonneg (x:=X i) (y:=X j)]
  have hwin':‖y‖≤S/4:=by
    have H:‖y‖≤‖y-X i‖+‖X i‖:=by simpa using norm_add_le (y-X i) (X i)
    linarith only [H,hy',(physical_radius_bounded c0 α hc0 hα i X).2,hwin]
  rw [exterior_coulomb_equals_bare δ hδ _ hd,fieldWindow_one S hS y hwin',mul_one]
  change physicalCoulombField 0 (y-X j)=scaledShortProfile (physicalRadius c0 α j X)
    (((physicalRadius c0 α j X)⁻¹)^2) fixedRadialLong (X j) y
  rw [actual_long_exterior_bare (physicalRadius c0 α j X) (actual_short_frame_radius_pos X hx c0 α hc0 hα j) _ _ hj]
  simp [physicalCoulombField]

def crossScalarIBP (P:(ι→PhysSpace)→ℝ)(c0 α:ℝ)(i j:ι)(X:ι→PhysSpace):ℝ :=
  -(∫ y,P X*fixedEll X c0 α j y*shortSActual c0 α i X y)+
  (∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
    (∫ y,shortDActual c0 α i l X y*(P X*fixedEll X c0 α j y)))+
  (∑ l:Fin 3,∫ y,shortHActual c0 α i l X y*
    (fderiv ℝ P X (electronicDirection i (physBasis l))*fixedEll X c0 α j y))

theorem actual_cross_scalar_IBP (P:(ι→PhysSpace)→ℝ)(hP:ContDiff ℝ 1 P)(hc:HasCompactSupport P)
    (δ S c0 α:ℝ)(hδ:0<δ)(hS:0<S)(hc0:0<c0)(hα:0<α)(i j:ι)(hij:i≠j)
    (hsep:∀ X∈tsupport P,4*δ≤dist (X i) (X j))
    (hwin:∀ X∈tsupport P,‖X i‖+globalRadius c0 α≤S/4):
    Integrable (crossScalarIBP P c0 α i j) (particleVolume ι) ∧
      (∫ X,crossScalarIBP P c0 α i j X ∂particleVolume ι)=0 := by
  let φ:=crossScalarTest P δ S j
  have hI:=actual_short_IBP_integrated φ (cross_scalar_test_C1 P hP δ S hδ j)
    (cross_scalar_test_compact P hc δ S hS j) c0 α hc0 hα i
  have he:localShortIBP φ c0 α i =ᵐ[particleVolume ι] crossScalarIBP P c0 α i j := by
    filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX
    by_cases hPX:X∈tsupport P
    · have hrep(y:PhysSpace)(hy:y∈ball (X i) (physicalRadius c0 α i X)):
        regularizedExteriorCoulomb δ (y-X j)*fieldWindow S y=fixedEll X c0 α j y :=
        actual_cross_long_replacement δ S c0 α hδ hS hc0 hα X hX.1 i j hij (hsep X hPX) (hwin X hPX) y hy
      have h1:(∫ y,φ (X,y)*shortSActual c0 α i X y)=(∫ y,P X*fixedEll X c0 α j y*shortSActual c0 α i X y):=by
        apply integral_congr_ae
        apply Eventually.of_forall;intro y
        change φ (X,y)*shortSActual c0 α i X y=P X*fixedEll X c0 α j y*shortSActual c0 α i X y
        by_cases hy:y∈ball (X i) (physicalRadius c0 α i X)
        · unfold φ crossScalarTest
          rw [mul_assoc (P X), hrep y hy]
        · rw [(short_actual_support c0 α hc0 hα X hX.1 i 0 y hy).2.2,mul_zero,mul_zero]
      have h2(l:Fin 3):(∫ y,shortDActual c0 α i l X y*φ (X,y))=
          (∫ y,shortDActual c0 α i l X y*(P X*fixedEll X c0 α j y)):=by
        apply integral_congr_ae
        apply Eventually.of_forall;intro y
        change shortDActual c0 α i l X y*φ (X,y)=shortDActual c0 α i l X y*(P X*fixedEll X c0 α j y)
        by_cases hy:y∈ball (X i) (physicalRadius c0 α i X)
        · unfold φ crossScalarTest
          rw [mul_assoc (P X),hrep y hy]
        · rw [(short_actual_support c0 α hc0 hα X hX.1 i l y hy).2.1,zero_mul,zero_mul]
      have h3(l:Fin 3):(∫ y,shortHActual c0 α i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0))=
          (∫ y,shortHActual c0 α i l X y*(fderiv ℝ P X (electronicDirection i (physBasis l))*fixedEll X c0 α j y)):=by
        apply integral_congr_ae
        apply Eventually.of_forall;intro y
        change shortHActual c0 α i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0)=shortHActual c0 α i l X y*(fderiv ℝ P X (electronicDirection i (physBasis l))*fixedEll X c0 α j y)
        by_cases hy:y∈ball (X i) (physicalRadius c0 α i X)
        · unfold φ
          rw [cross_scalar_test_electronic_derivative P hP δ S hδ i j hij X _ y,mul_assoc (fderiv ℝ P X _),hrep y hy]
        · rw [(short_actual_support c0 α hc0 hα X hX.1 i l y hy).1,zero_mul,zero_mul]
      unfold localShortIBP crossScalarIBP
      simp_rw [h1,h2,h3]
    · have hP0:P X=0:=by by_contra hh; exact hPX (subset_tsupport _ hh)
      have hdP:fderiv ℝ P X=0:=by
        by_contra hh
        exact hPX (tsupport_fderiv_subset ℝ (subset_tsupport _ hh))
      unfold localShortIBP crossScalarIBP φ
      simp_rw [cross_scalar_test_electronic_derivative P hP δ S hδ i j hij X]
      simp [crossScalarTest,hP0,hdP]
  exact ⟨hI.1.congr he,(integral_congr_ae he).symm.trans hI.2⟩

end NeutralFrohlichFock
