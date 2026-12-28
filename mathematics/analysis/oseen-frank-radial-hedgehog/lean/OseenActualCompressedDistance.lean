import OseenActualCompressedEnergy
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

def fieldDistanceDensity (u w:Vec3→Vec3) (y:Vec3) := vdot (u y-w y) (u y-w y)
def gradientDistanceDensity (J K:Vec3→Fin 3→Fin 3→ℝ) (y:Vec3) := frobSq (fun i j=>J y i j-K y i j)
def h1SquaredDistance (u w:Vec3→Vec3) (J K:Vec3→Fin 3→Fin 3→ℝ) :=
  (∫ y in euclideanUnitBall,fieldDistanceDensity u w y)+(∫ y in euclideanUnitBall,gradientDistanceDensity J K y)

theorem fieldDistanceDensityBound (u w:Vec3) : vdot (u-w) (u-w)≤2*(vdot u u+vdot w w) := by
  unfold vdot
  simp only [Pi.sub_apply]
  nlinarith only [sq_nonneg (u 0+w 0),sq_nonneg (u 1+w 1),sq_nonneg (u 2+w 2)]

theorem gradientDistanceDensityBound (J K:Fin 3→Fin 3→ℝ) :
    frobSq (fun i j=>J i j-K i j)≤2*(frobSq J+frobSq K) := by
  unfold frobSq vdot
  nlinarith only [sq_nonneg (J 0 0+K 0 0),sq_nonneg (J 0 1+K 0 1),sq_nonneg (J 0 2+K 0 2),
    sq_nonneg (J 1 0+K 1 0),sq_nonneg (J 1 1+K 1 1),sq_nonneg (J 1 2+K 1 2),
    sq_nonneg (J 2 0+K 2 0),sq_nonneg (J 2 1+K 2 1),sq_nonneg (J 2 2+K 2 2)]

theorem distanceIntegrabilities (u w:Vec3→Vec3) (J K:Vec3→Fin 3→Fin 3→ℝ)
    (hu:IntegrableOn (fun y=>vdot (u y) (u y)) euclideanUnitBall volume)
    (hw:IntegrableOn (fun y=>vdot (w y) (w y)) euclideanUnitBall volume)
    (hJ:IntegrableOn (fun y=>frobSq (J y)) euclideanUnitBall volume)
    (hK:IntegrableOn (fun y=>frobSq (K y)) euclideanUnitBall volume)
    (hum:∀ i,Measurable (fun y=>u y i)) (hwm:∀ i,Measurable (fun y=>w y i))
    (hJm:∀ i j,Measurable (fun y=>J y i j)) (hKm:∀ i j,Measurable (fun y=>K y i j)) :
    IntegrableOn (fieldDistanceDensity u w) euclideanUnitBall volume ∧ IntegrableOn (gradientDistanceDensity J K) euclideanUnitBall volume := by
  refine ⟨((hu.add hw).const_mul 2).mono' ?_ ?_,((hJ.add hK).const_mul 2).mono' ?_ ?_⟩
  · apply Measurable.aestronglyMeasurable
    unfold fieldDistanceDensity vdot
    simp only [Pi.sub_apply]
    fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold fieldDistanceDensity vdot; nlinarith only [sq_nonneg ((u y-w y) 0),sq_nonneg ((u y-w y) 1),sq_nonneg ((u y-w y) 2)])]
    exact fieldDistanceDensityBound _ _
  · apply Measurable.aestronglyMeasurable
    unfold gradientDistanceDensity frobSq vdot
    fun_prop
  · filter_upwards with y
    unfold gradientDistanceDensity
    rw [Real.norm_eq_abs,abs_of_nonneg (frobSq_nonneg _)]
    exact gradientDistanceDensityBound _ _

theorem actualDistanceIntegrabilities (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (fieldDistanceDensity (cartField T γ l0 l r r0 N) radialCartesian) euclideanUnitBall volume ∧
    IntegrableOn (gradientDistanceDensity (Jcart T γ l0 l r r0 N) radialGradient) euclideanUnitBall volume := by
  apply distanceIntegrabilities _ _ _ _ (actualFieldSquareIntegrable T γ l0 l r r0 N hT hγ h1 h2 h3 hN)
    radialFieldSquareIntegrable (actualGradientSquareIntegrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN) radialGradientSquareIntegrable
    (cartComponentMeasurable T γ l0 l r r0 N hT hγ h1 h2 h3) _ (gradientEntryMeasurable _) (gradientEntryMeasurable _)
  intro i; unfold radialCartesian
  exact (measurable_pi_apply i).div radius_continuous.measurable

theorem fieldDistanceSupported (T γ l0 l r r0 N:ℝ) :
    ∀ᵐ y∂volume,y∉euclideanUnitBall→fieldDistanceDensity (cartField T γ l0 l r r0 N) radialCartesian y=0 := by
  apply Filter.Eventually.of_forall
  intro y hy
  rw [memBallRadius] at hy
  simp [fieldDistanceDensity,cartExteriorRadial T γ l0 l r r0 N y (le_of_not_gt hy),vdot]

theorem gradientDistanceSupported (T γ l0 l r r0 N:ℝ) :
    ∀ᵐ y∂volume,y∉euclideanUnitBall→gradientDistanceDensity (Jcart T γ l0 l r r0 N) radialGradient y=0 := by
  filter_upwards [aeRadiusNotOne] with y hy
  intro hn
  rw [memBallRadius] at hn
  have hh:1<radius y:=lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hy)
  simp [gradientDistanceDensity,cartExteriorDerivative T γ l0 l r r0 N y hh,frobSq,vdot]

theorem compressedFieldDistanceScale (T γ l0 l r r0 N s:ℝ) (hs:0<s) (y:Vec3) :
    fieldDistanceDensity (compressedField T γ l0 l r r0 N s) radialCartesian y =
      fieldDistanceDensity (cartField T γ l0 l r r0 N) radialCartesian (s • y) := by
  simp only [fieldDistanceDensity,compressedField,radialScale s y hs]

theorem compressedGradientDistanceScaleAE (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y∂volume,gradientDistanceDensity (compressedGradient T γ l0 l r r0 N s) radialGradient y =
      s^2*gradientDistanceDensity (Jcart T γ l0 l r r0 N) radialGradient (s • y) := by
  filter_upwards [compressedGradientAE T γ l0 l r r0 N s hs hT hγ h1 h2 h3 hN,nonzeroAE] with y hy h0
  unfold gradientDistanceDensity
  rw [hy,radialGradientScale s y hs h0,←scaleFrobSq]
  congr 1
  funext i j
  ring

theorem compressedDistanceExact (T γ l0 l r r0 N s:ℝ)
    (hs:1≤s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    h1SquaredDistance (compressedField T γ l0 l r r0 N s) radialCartesian (compressedGradient T γ l0 l r r0 N s) radialGradient =
      (s^3)⁻¹*(∫ y in euclideanUnitBall,fieldDistanceDensity (cartField T γ l0 l r r0 N) radialCartesian y)+
      s⁻¹*(∫ y in euclideanUnitBall,gradientDistanceDensity (Jcart T γ l0 l r r0 N) radialGradient y) := by
  have hs0:0<s:=by linarith
  obtain ⟨hu,hJ⟩:=actualDistanceIntegrabilities T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  unfold h1SquaredDistance
  simp_rw [compressedFieldDistanceScale T γ l0 l r r0 N s hs0]
  rw [scaleSupportedIntegral s hs hu (fieldDistanceSupported T γ l0 l r r0 N)]
  have he:=ae_mono (Measure.restrict_le_self (s:=euclideanUnitBall) (μ:=volume)) (compressedGradientDistanceScaleAE T γ l0 l r r0 N s hs0 hT hγ h1 h2 h3 hN)
  have hgrad : (∫ y in euclideanUnitBall,gradientDistanceDensity (compressedGradient T γ l0 l r r0 N s) radialGradient y)=
    (∫ y in euclideanUnitBall,s^2*gradientDistanceDensity (Jcart T γ l0 l r r0 N) radialGradient (s • y)) := integral_congr_ae he
  rw [hgrad,integral_const_mul,scaleSupportedIntegral s hs hJ (gradientDistanceSupported T γ l0 l r r0 N)]
  field_simp [hs0.ne']

#print axioms compressedDistanceExact
end OseenRecovery
