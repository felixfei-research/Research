import CircleLegLength
import SmoothPaths

open Real Set Function
open scoped ContDiff ENNReal
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift BaseLeg BasePath)

def LegLift.shift {p : IntrinsicBaseLeg} (l : LegLift p) (k : ℤ) : LegLift p where
  a := fun q => l.a q + (k:ℝ)*turn
  b := fun q => l.b (q.1,q.2-(k:ℝ)*turn)
  ha := l.ha.add contDiff_const
  hb := l.hb.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  onLeg t ht := by
    obtain ⟨hL,hR,hp,hf,hg,hd⟩ := l.onLeg t ht
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x
      change l.b (t,l.a (t,x)+(k:ℝ)*turn-(k:ℝ)*turn) = x
      rw [add_sub_cancel_right]
      exact hL x
    · intro x
      change l.a (t,l.b (t,x-(k:ℝ)*turn))+(k:ℝ)*turn = x
      have H : l.a (t,l.b (t,x-(k:ℝ)*turn)) = x-(k:ℝ)*turn := hR _
      rw [H,sub_add_cancel]
    · intro x
      rw [hp x]
      ring
    · intro x
      exact (Circle.exp_eq_exp.mpr ⟨k,rfl⟩).trans (hf x)
    · intro x
      have H : Circle.exp (x-(k:ℝ)*turn) = Circle.exp x :=
        Circle.exp_eq_exp.mpr ⟨-k,by push_cast; ring⟩
      rw [hg,H]
    · intro x
      have H := (spacePartial_hasDerivAt l.ha t x).add_const ((k:ℝ)*turn)
      have K := spacePartial_hasDerivAt (l.ha.add (contDiff_const (c := (k:ℝ)*turn))) t x
      exact K.unique H ▸ hd x

theorem leg_lift_at_prescribed_start (p : IntrinsicBaseLeg) (a : SmoothLift)
    (h : projectedMap a = p.f 0) :
    ∃ l : LegLift p, l.liftAt 0 = a := by
  let l := p.getLift
  have h0 : (0:ℝ) ∈ Icc 0 p.T := ⟨le_rfl,p.hT.le⟩
  have H : projectedMap a = projectedMap (l.atTime 0 h0) := h.trans (l.project 0 h0).symm
  obtain ⟨k,hk⟩ := (projectedMap_same_iff _ _).mp H
  refine ⟨l.shift k,?_⟩
  rw [(l.shift k).liftAt_eq 0 h0]
  apply SmoothLift.ext_f
  funext x
  exact (hk x).symm

inductive IntrinsicBasePath : (Circle → Circle) → (Circle → Circle) → Type
  | nil (a) : IntrinsicBasePath a a
  | step (q : IntrinsicBaseLeg) {b} : IntrinsicBasePath (q.f q.T) b → IntrinsicBasePath (q.f 0) b

def IntrinsicBasePath.length {a b} : IntrinsicBasePath a b → ℝ → ℝ≥0∞
  | .nil _, _ => 0
  | .step p q, s => p.length s + q.length s

theorem intrinsic_base_path_lifts_from {a b} (P : IntrinsicBasePath a b) (s : ℝ)
    (A : SmoothLift) (hA : projectedMap A = a) :
    ∃ B : SmoothLift, projectedMap B = b ∧
      ∃ Q : BasePath A B, Q.JointSmooth ∧ Q.length s = P.length s := by
  induction P generalizing A with
  | nil => exact ⟨A,hA,.nil _,trivial,rfl⟩
  | step p tail IH =>
    obtain ⟨l,hl⟩ := leg_lift_at_prescribed_start p A hA
    let q := l.toBaseLeg
    let M := l.liftAt p.T
    have ht : p.T ∈ Icc 0 p.T := ⟨p.hT.le,le_rfl⟩
    have hM : projectedMap M = p.f p.T :=
      (congrArg projectedMap (l.liftAt_eq p.T ht)).trans (l.project p.T ht)
    obtain ⟨B,hB,R,hR,he⟩ := IH M hM
    have E : q.lift 0 = A := hl
    cases E
    exact ⟨B,hB,.step q R,⟨l.toBaseLeg_jointSmooth,hR⟩,by
      change q.length s + R.length s = p.length s + tail.length s
      rw [l.base_length s,he]⟩

#print axioms intrinsic_base_path_lifts_from
end VirasoroCircleLift
