import ChasmanActualWeakBiharmonic
import ChasmanActualExplicitBallMode

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1600000

lemma plate_ball_pair_linear_left {d:ℕ}{F L T:(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hL:MemLp L 2 (volume.restrict (actualOriginBall d)))
    (hT:MemLp T 2 (volume.restrict (actualOriginBall d)))(a b:ℝ):
    plateBallPair (fun x=>a*F x+b*L x) T=
      a*plateBallPair F T+b*plateBallPair L T:=by
  unfold plateBallPair
  have E:(fun x=>(a*F x+b*L x)*T x)=(fun x=>a*(F x*T x)+b*(L x*T x)):=by funext x;ring
  have I:Integrable (fun x=>a*(F x*T x)) (volume.restrict (actualOriginBall d)):=
    (hF.integrable_mul hT).const_mul a
  have J:Integrable (fun x=>b*(L x*T x)) (volume.restrict (actualOriginBall d)):=
    (hL.integrable_mul hT).const_mul b
  rw [E,integral_add I J]
  simp only [integral_const_mul]

def plateHelmholtzFactor {d:ℕ}(s b:ℝ)(F:(Fin d→ℝ)→ℝ)
    (H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):ℝ:=
  (b/(s+b))*F x+(-1/(s+b))*plateTraceH H x

def plateModifiedFactor {d:ℕ}(s b:ℝ)(F:(Fin d→ℝ)→ℝ)
    (H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):ℝ:=
  (s/(s+b))*F x+(1/(s+b))*plateTraceH H x

lemma plate_actual_factors_sum {d:ℕ}{s b:ℝ}(h:s+b≠0)(F:(Fin d→ℝ)→ℝ)
    (H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    plateHelmholtzFactor s b F H x+plateModifiedFactor s b F H x=F x:=by
  unfold plateHelmholtzFactor plateModifiedFactor
  field_simp [h];ring

lemma plate_helmholtz_factor_memLp {d:ℕ}{F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hW:PlateWeakH2 (actualOriginBall d) F G H)(s b:ℝ):
    MemLp (plateHelmholtzFactor s b F H) 2 (volume.restrict (actualOriginBall d)):=
  (hW.1.const_mul _).add ((plate_trace_hessian_memLp hW).const_mul _)

lemma plate_modified_factor_memLp {d:ℕ}{F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hW:PlateWeakH2 (actualOriginBall d) F G H)(s b:ℝ):
    MemLp (plateModifiedFactor s b F H) 2 (volume.restrict (actualOriginBall d)):=
  (hW.1.const_mul _).add ((plate_trace_hessian_memLp hW).const_mul _)

/-- Actual L² factors of the first weak ball eigenfunction satisfy
the separated Helmholtz and modified Helmholtz equations in distributions.
The denominator is the positive algebraic frequency gap; no boundary
regularity or classical ODE is assumed. -/
theorem plate_actual_first_factor_distributions {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hω:0<plateFirstRayleigh (actualOriginBall d) σ τ)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(hMean:(∫x in actualOriginBall d,F x)=0)
    (hE:PlateBallWeakFirstEigen σ τ F G H):
    let s:=actualBallFrequency d σ τ
    let b:=s+τ
    let U:=plateHelmholtzFactor s b F H
    let V:=plateModifiedFactor s b F H
    MemLp U 2 (volume.restrict (actualOriginBall d)) ∧
    MemLp V 2 (volume.restrict (actualOriginBall d)) ∧
    (∀x,U x+V x=F x) ∧
    (∀T:PlateCompactTest d,plateBallPair U T.laplace.f= -s*plateBallPair U T.f) ∧
    (∀T:PlateCompactTest d,plateBallPair V T.laplace.f=b*plateBallPair V T.f):=by
  let s:=actualBallFrequency d σ τ
  let b:=s+τ
  have hf:=actual_ball_frequency_positive hτ hω
  have hs:0<s:=hf.1
  have hsb:s*b=plateFirstRayleigh (actualOriginBall d) σ τ:=hf.2
  have hb:0<b:=by dsimp [b]; linarith
  have hn:s+b≠0:=ne_of_gt (add_pos hs hb)
  have hL:=plate_trace_hessian_memLp hW
  dsimp only []
  refine ⟨plate_helmholtz_factor_memLp hW s b,plate_modified_factor_memLp hW s b,
    plate_actual_factors_sum hn F H,?_,?_⟩
  · intro T
    have E:=plate_actual_first_biharmonic_distribution hd hW hMean hE T
    rw [←plate_laplace_trace_weak hW T.laplace,←plate_laplace_trace_weak hW T,←hsb] at E
    change plateBallPair (plateHelmholtzFactor s b F H) T.laplace.f=
      -s*plateBallPair (plateHelmholtzFactor s b F H) T.f
    unfold plateHelmholtzFactor
    rw [plate_ball_pair_linear_left hW.1 hL T.laplace.memLp,
      plate_ball_pair_linear_left hW.1 hL T.memLp,←plate_laplace_trace_weak hW T]
    field_simp [hn]
    have hbt:b=s+τ:=rfl
    nlinarith only [E,hbt]
  · intro T
    have E:=plate_actual_first_biharmonic_distribution hd hW hMean hE T
    rw [←plate_laplace_trace_weak hW T.laplace,←plate_laplace_trace_weak hW T,←hsb] at E
    change plateBallPair (plateModifiedFactor s b F H) T.laplace.f=
      b*plateBallPair (plateModifiedFactor s b F H) T.f
    unfold plateModifiedFactor
    rw [plate_ball_pair_linear_left hW.1 hL T.laplace.memLp,
      plate_ball_pair_linear_left hW.1 hL T.memLp,←plate_laplace_trace_weak hW T]
    field_simp [hn]
    have hbt:b=s+τ:=rfl
    nlinarith only [E,hbt]

#print axioms plate_actual_factors_sum
#print axioms plate_helmholtz_factor_memLp
#print axioms plate_modified_factor_memLp
#print axioms plate_actual_first_factor_distributions
end
end ChasmanFreePlate
