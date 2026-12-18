import CircleGlue

open Real Set Function MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift BaseLeg CentralLeg CentralPath CenterPoint)

def CircleCenterPoint := (Circle → Circle) × ℝ

def projectCenter (a : CenterPoint) : CircleCenterPoint := (projectedMap a.1,a.2)

structure IntrinsicCentralLeg where
  base : IntrinsicBaseLeg
  A : ℝ → ℝ
  hA : ContDiff ℝ ∞ A

def IntrinsicCentralLeg.start (p : IntrinsicCentralLeg) : CircleCenterPoint := (p.base.f 0,p.A 0)
def IntrinsicCentralLeg.finish (p : IntrinsicCentralLeg) : CircleCenterPoint := (p.base.f p.base.T,p.A p.base.T)

def IntrinsicCentralLeg.speed (p : IntrinsicCentralLeg) (s t : ℝ) : ℝ≥0∞ :=
  let E := VirasoroCollapse.normSq s (p.base.euler t)
  if E = (⊤ : ℝ≥0∞) then ⊤
    else ENNReal.ofReal (Real.sqrt (E.toReal+(deriv p.A t-p.base.drift t)^2))

def IntrinsicCentralLeg.length (p : IntrinsicCentralLeg) (s : ℝ) :=
  ∫⁻ t in Icc 0 p.base.T, p.speed s t

def LegLift.toCentralLeg {p : IntrinsicCentralLeg} (l : LegLift p.base) : CentralLeg where
  base := l.toBaseLeg
  A := p.A
  At := deriv p.A
  center_cont := p.hA.continuous.continuousOn
  center_deriv_cont := (p.hA.continuous_deriv (by simp)).continuousOn
  center_deriv t _ := (p.hA.differentiable (by simp) t).hasDerivAt

theorem LegLift.central_length {p : IntrinsicCentralLeg} (l : LegLift p.base) (s : ℝ) :
    l.toCentralLeg.length s = p.length s := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hE : l.toCentralLeg.base.euler t = p.base.euler t := by
    funext x
    rw [l.actual_euler t ht]
    unfold BaseLeg.euler
    change (timePartial l.a (t,(l.liftAt t).inv x) : ℂ) = _
    rw [l.liftAt_eq t ht]
    rfl
  unfold CentralLeg.speed IntrinsicCentralLeg.speed
  rw [hE]
  rfl

theorem LegLift.toCentralLeg_jointSmooth {p : IntrinsicCentralLeg} (l : LegLift p.base) :
    l.toCentralLeg.JointSmooth :=
  ⟨l.toBaseLeg_jointSmooth,VirasoroDistance.SmoothExt.of_global p.hA⟩

inductive IntrinsicCentralPath : CircleCenterPoint → CircleCenterPoint → Type
  | nil (a) : IntrinsicCentralPath a a
  | step (q : IntrinsicCentralLeg) {b} :
      IntrinsicCentralPath q.finish b → IntrinsicCentralPath q.start b

def IntrinsicCentralPath.length {a b} : IntrinsicCentralPath a b → ℝ → ℝ≥0∞
  | .nil _, _ => 0
  | .step p q, s => p.length s + q.length s

theorem intrinsic_central_path_lifts_from {a b} (P : IntrinsicCentralPath a b) (s : ℝ)
    (A : CenterPoint) (hA : projectCenter A = a) :
    ∃ B : CenterPoint, projectCenter B = b ∧
      ∃ Q : CentralPath A B, Q.JointSmooth ∧ Q.length s = P.length s := by
  induction P generalizing A with
  | nil => exact ⟨A,hA,.nil _,trivial,rfl⟩
  | step p tail IH =>
    obtain ⟨l,hl⟩ := leg_lift_at_prescribed_start p.base A.1 (congrArg Prod.fst hA)
    let q := l.toCentralLeg (p := p)
    have ht : p.base.T ∈ Icc 0 p.base.T := ⟨p.base.hT.le,le_rfl⟩
    have hM : projectCenter q.finish = p.finish := by
      apply Prod.ext
      · change projectedMap (l.liftAt p.base.T) = p.base.f p.base.T
        rw [l.liftAt_eq p.base.T ht,l.project]
      · rfl
    obtain ⟨B,hB,R,hR,he⟩ := IH q.finish hM
    have HA : q.start = A := Prod.ext hl (congrArg Prod.snd hA).symm
    let S : CentralPath q.start B := .step q R
    have HS : S.JointSmooth := ⟨l.toCentralLeg_jointSmooth,hR⟩
    refine ⟨B,hB,S.castEnds HA rfl,HS.castEnds HA rfl,?_⟩
    rw [CentralPath.castEnds_length]
    change q.length s + R.length s = p.length s + tail.length s
    rw [l.central_length s,he]

#print axioms intrinsic_central_path_lifts_from
end VirasoroCircleLift
