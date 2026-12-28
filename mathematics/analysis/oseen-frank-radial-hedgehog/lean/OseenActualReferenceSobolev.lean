import OseenActualPhysicalConclusion
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

theorem radialGradientSquare (y:Vec3) (hy:radius y≠0) : frobSq (radialGradient y)=2/(radius y)^2 := by
  have hs : radius y^2=vdot y y := by unfold radius; exact Real.sq_sqrt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])
  unfold frobSq vdot radialGradient
  simp only [radialCartesianEntry y hy]
  simp [show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  field_simp [hy]
  unfold vdot at hs
  linear_combination (radius y^2-(y 0*y 0+y 1*y 1+y 2*y 2))*hs

theorem radialUnit (y:Vec3) (hy:radius y≠0) : vdot (radialCartesian y) (radialCartesian y)=1 := by
  have hs : radius y^2=vdot y y := by unfold radius; exact Real.sq_sqrt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])
  unfold vdot radialCartesian
  field_simp [hy]
  unfold vdot at hs
  linarith

theorem nonzeroAE : ∀ᵐ y:Vec3,y≠0 := by
  have h:∀ᵐ y:Vec3,y 1≠0 := by rw [ae_iff]; simpa using planeNull
  filter_upwards [h] with y hy
  intro h0; apply hy; simp [h0]

theorem nonzeroAEBall : ∀ᵐ y ∂volume.restrict euclideanUnitBall,y≠0 :=
  ae_mono Measure.restrict_le_self nonzeroAE

theorem radialGradientSquareIntegrable : IntegrableOn (fun y=>frobSq (radialGradient y)) euclideanUnitBall volume := by
  apply (radialPenaltyIntegrable.const_mul (1/2)).congr
  filter_upwards [nonzeroAEBall] with y hy
  have hr:radius y≠0:=(ballRadiusPositive y hy).ne'
  rw [radialGradientSquare y hr]
  unfold radialPenalty
  ring

theorem radialFieldSquareIntegrable : IntegrableOn (fun y=>vdot (radialCartesian y) (radialCartesian y)) euclideanUnitBall volume := by
  apply (integrableOn_const (C:=(1:ℝ)) ballFinite).congr
  filter_upwards [nonzeroAEBall] with y hy
  exact (radialUnit y (ballRadiusPositive y hy).ne').symm

#print axioms radialGradientSquare
#print axioms radialGradientSquareIntegrable
#print axioms radialFieldSquareIntegrable
end OseenRecovery
