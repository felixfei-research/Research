import OseenActualCompressedH1
open Set Real MeasureTheory Filter
noncomputable section
namespace OseenRecovery

def splayDensity (J:Vec3→Fin 3→Fin 3→ℝ) (y:Vec3) := (divcart (J y))^2
def twistDensity (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (y:Vec3) := (vdot (u y) (curl3 (J y)))^2
def bendDensity (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (y:Vec3) := vdot (cross3 (u y) (curl3 (J y))) (cross3 (u y) (curl3 (J y)))

theorem generalFrankIntegrability (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ)
    (hG:IntegrableOn (fun y=>frobSq (J y)) euclideanUnitBall volume)
    (hMeas:∀ i j,Measurable (fun y=>J y i j)) (hu:∀ i,Measurable (fun y=>u y i))
    (hunit:∀ᵐ y∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1) :
    IntegrableOn (splayDensity J) euclideanUnitBall volume ∧
    IntegrableOn (twistDensity u J) euclideanUnitBall volume ∧
    IntegrableOn (bendDensity u J) euclideanUnitBall volume := by
  refine ⟨(hG.const_mul 3).mono' ?_ ?_,(hG.const_mul 2).mono' ?_ ?_,(hG.const_mul 2).mono' ?_ ?_⟩
  · apply Measurable.aestronglyMeasurable
    unfold splayDensity divcart; fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact divSquareBound _
  · apply Measurable.aestronglyMeasurable
    unfold twistDensity vdot curl3
    simp
    fun_prop
  · filter_upwards [hunit] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold twistDensity
    exact (dotSquareLe _ _).trans (by rw [hy,one_mul]; exact curlSquareBound _)
  · apply Measurable.aestronglyMeasurable
    unfold bendDensity cross3 curl3 vdot
    simp
    fun_prop
  · filter_upwards [hunit] with y hy
    unfold bendDensity
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold vdot; nlinarith only [sq_nonneg ((cross3 (u y) (curl3 (J y))) 0),sq_nonneg ((cross3 (u y) (curl3 (J y))) 1),sq_nonneg ((cross3 (u y) (curl3 (J y))) 2)])]
    rw [crossDotIdentity,hy,one_mul]
    exact (sub_le_self _ (sq_nonneg _)).trans (curlSquareBound _)


def frankDensity (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (k:Fin 3→ℝ) (y:Vec3) :=
  k 0*splayDensity J y+k 1*twistDensity u J y+k 2*bendDensity u J y

theorem frankDensityIntegral (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (k:Fin 3→ℝ)
    (hs:IntegrableOn (splayDensity J) euclideanUnitBall volume)
    (ht:IntegrableOn (twistDensity u J) euclideanUnitBall volume)
    (hb:IntegrableOn (bendDensity u J) euclideanUnitBall volume) :
    frankEnergy u J k=(∫ y in euclideanUnitBall,frankDensity u J k y) := by
  unfold frankEnergy frankDensity
  have h1 := integral_add ((hs.const_mul (k 0)).add (ht.const_mul (k 1))) (hb.const_mul (k 2))
  have h2 := integral_add (hs.const_mul (k 0)) (ht.const_mul (k 1))
  change (∫ y in euclideanUnitBall,(k 0*splayDensity J y+k 1*twistDensity u J y)+k 2*bendDensity u J y)=_ at h1
  change (∫ y in euclideanUnitBall,k 0*splayDensity J y+k 1*twistDensity u J y)=_ at h2
  simp only [Pi.add_apply] at h1
  rw [h1,h2]
  simp only [integral_const_mul,splayDensity,twistDensity,bendDensity]

theorem frankDensityIntegrable (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (k:Fin 3→ℝ)
    (hs:IntegrableOn (splayDensity J) euclideanUnitBall volume)
    (ht:IntegrableOn (twistDensity u J) euclideanUnitBall volume)
    (hb:IntegrableOn (bendDensity u J) euclideanUnitBall volume) :
    IntegrableOn (frankDensity u J k) euclideanUnitBall volume :=
  ((hs.const_mul _).add (ht.const_mul _)).add (hb.const_mul _)

theorem frankDensityScale (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (k:Fin 3→ℝ) (s:ℝ) (y:Vec3) :
    frankDensity u (fun y i j=>s*J y i j) k y=s^2*frankDensity u J k y := by
  unfold frankDensity splayDensity twistDensity bendDensity divcart curl3 cross3 vdot
  simp
  ring

theorem gradientEntryMeasurable (u:Vec3→Vec3) (i j:Fin 3) : Measurable (fun y=>linearMatrix (fderiv ℝ u y) i j) :=
  (measurable_pi_apply i).comp ((show Continuous (fun L:Vec3→L[ℝ]Vec3=>L (Pi.single j 1)) by fun_prop).measurable.comp (measurable_fderiv ℝ u))

theorem radialEnergyIntegrabilities :
    IntegrableOn (splayDensity radialGradient) euclideanUnitBall volume ∧
    IntegrableOn (twistDensity radialCartesian radialGradient) euclideanUnitBall volume ∧
    IntegrableOn (bendDensity radialCartesian radialGradient) euclideanUnitBall volume := by
  apply generalFrankIntegrability radialCartesian radialGradient radialGradientSquareIntegrable (gradientEntryMeasurable radialCartesian)
  · intro i; unfold radialCartesian; exact (measurable_pi_apply i).div radius_continuous.measurable
  · filter_upwards [nonzeroAEBall] with y hy
    exact radialUnit y (ballRadiusPositive y hy).ne'

theorem compressedEnergyIntegrabilities (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (splayDensity (compressedGradient T γ l0 l r r0 N s)) euclideanUnitBall volume ∧
    IntegrableOn (twistDensity (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s)) euclideanUnitBall volume ∧
    IntegrableOn (bendDensity (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s)) euclideanUnitBall volume :=
  generalFrankIntegrability _ _ (compressedGradientSquareIntegrable T γ l0 l r r0 N s hs hT hγ hp0 h1 h2 h3 hp1 hN)
    (gradientEntryMeasurable _) (fun i=>(cartComponentMeasurable T γ l0 l r r0 N hT hγ h1 h2 h3 i).comp (by fun_prop))
    (compressedFieldUnitAE T γ l0 l r r0 N s hs hT hγ h1 h2 h3 hN)

#print axioms generalFrankIntegrability
#print axioms compressedEnergyIntegrabilities
end OseenRecovery
