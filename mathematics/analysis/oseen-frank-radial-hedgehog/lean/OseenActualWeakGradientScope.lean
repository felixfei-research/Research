import OseenActualReferenceSobolev
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

-- Explicit distributional weak-gradient identity on the unit ball.
def WeakGradientIdentity (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) : Prop :=
  ∀ (i j:Fin 3) (φ:Vec3→ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ euclideanUnitBall →
      (∫ y in euclideanUnitBall,u y i*(fderiv ℝ φ y (Pi.single j 1))) =
      -(∫ y in euclideanUnitBall,J y i j*φ y)

def H1Data (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) : Prop :=
  IntegrableOn (fun y=>vdot (u y) (u y)) euclideanUnitBall volume ∧
  IntegrableOn (fun y=>frobSq (J y)) euclideanUnitBall volume ∧ WeakGradientIdentity u J

-- Generic Sobolev bridge retained explicitly: the standard locally-Lipschitz weak
-- derivative theorem plus removability of one point in dimension three for bounded u
-- with square-integrable classical gradient. It is *not* a proved axiom here.
def PuncturedLipschitzBridge : Prop :=
  ∀ u:Vec3→Vec3,
    (∀ y∈euclideanUnitBall,y≠0→LocalLipAt u y) →
    (∀ᵐ y ∂volume.restrict euclideanUnitBall,DifferentiableAt ℝ u y) →
    (∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1) →
    IntegrableOn (fun y=>vdot (u y) (u y)) euclideanUnitBall volume →
    IntegrableOn (fun y=>frobSq (linearMatrix (fderiv ℝ u y))) euclideanUnitBall volume →
      WeakGradientIdentity u (fun y=>linearMatrix (fderiv ℝ u y))

theorem actualH1Conditional (bridge:PuncturedLipschitzBridge) (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    H1Data (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) := by
  have hu:=actualFieldSquareIntegrable T γ l0 l r r0 N hT hγ h1 h2 h3 hN
  have hJ:=actualGradientSquareIntegrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  exact ⟨hu,hJ,bridge _ (actualPuncturedBallLocalLip T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN)
    (actualFieldDifferentiableAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN)
    (actualFieldUnitAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN) hu hJ⟩

theorem actualRadialH1Conditional (bridge:PuncturedLipschitzBridge) :
    H1Data radialCartesian radialGradient := by
  have hlocal : ∀ y∈euclideanUnitBall,y≠0→LocalLipAt radialCartesian y:=fun y _ hy=>radialLocalLip y (ballRadiusPositive y hy)
  have hdiff:∀ᵐ y ∂volume.restrict euclideanUnitBall,DifferentiableAt ℝ radialCartesian y:=by
    filter_upwards [nonzeroAEBall] with y hy
    exact radialCartesian_diff y (ballRadiusPositive y hy).ne'
  have hunit:∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (radialCartesian y) (radialCartesian y)=1:=by
    filter_upwards [nonzeroAEBall] with y hy
    exact radialUnit y (ballRadiusPositive y hy).ne'
  exact ⟨radialFieldSquareIntegrable,radialGradientSquareIntegrable,
    bridge _ hlocal hdiff hunit radialFieldSquareIntegrable radialGradientSquareIntegrable⟩

#print axioms actualH1Conditional
#print axioms actualRadialH1Conditional
end OseenRecovery
