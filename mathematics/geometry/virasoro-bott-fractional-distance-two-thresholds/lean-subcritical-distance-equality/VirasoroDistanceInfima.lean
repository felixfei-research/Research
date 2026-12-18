import VirasoroPathLengths

noncomputable section
namespace VirasoroDistance
open Set
open scoped ENNReal

abbrev CenterPoint := SmoothLift × ℝ

def CentralLeg.start (l : CentralLeg) : CenterPoint := (l.base.lift 0,l.A 0)
def CentralLeg.finish (l : CentralLeg) : CenterPoint := (l.base.lift l.base.duration,l.A l.base.duration)

inductive BasePath : SmoothLift → SmoothLift → Type
  | nil (g : SmoothLift) : BasePath g g
  | step (l : BaseLeg) {ψ : SmoothLift} (tail : BasePath (l.lift l.duration) ψ) :
      BasePath (l.lift 0) ψ

def BasePath.length {φ ψ : SmoothLift} : BasePath φ ψ → ℝ → ℝ≥0∞
  | .nil _, _ => 0
  | .step l tail, s => l.length s + tail.length s

inductive CentralPath : CenterPoint → CenterPoint → Type
  | nil (g : CenterPoint) : CentralPath g g
  | step (l : CentralLeg) {ψ : CenterPoint} (tail : CentralPath l.finish ψ) :
      CentralPath l.start ψ

def CentralPath.length {φ ψ : CenterPoint} : CentralPath φ ψ → ℝ → ℝ≥0∞
  | .nil _, _ => 0
  | .step l tail, s => l.length s + tail.length s

def CentralPath.append {a b c : CenterPoint} : CentralPath a b → CentralPath b c → CentralPath a c
  | .nil _, p => p
  | .step l tail, p => .step l (tail.append p)

theorem CentralPath.append_length {a b c : CenterPoint}
    (p : CentralPath a b) (q : CentralPath b c) (s : ℝ) :
    (p.append q).length s = p.length s+q.length s := by
  induction p with
  | nil => simp [CentralPath.append,CentralPath.length]
  | step l tail IH => simp [CentralPath.append,CentralPath.length,IH,add_assoc]

def CentralPath.project {a b : CenterPoint} : CentralPath a b → BasePath a.1 b.1
  | .nil x => .nil x.1
  | .step l tail => .step l.base tail.project

theorem CentralPath.project_le {a b : CenterPoint} (p : CentralPath a b) (s : ℝ) :
    p.project.length s ≤ p.length s := by
  induction p with
  | nil => simp [CentralPath.project,CentralPath.length,BasePath.length]
  | step l tail IH =>
    exact add_le_add (l.projection_le s) IH

theorem CentralPath.cast_start_length {a a' b : CenterPoint}
    (h : a = a') (p : CentralPath a b) (s : ℝ) : ((h ▸ p) : CentralPath a' b).length s = p.length s := by
  cases h
  rfl

theorem BasePath.horizontalLift {φ ψ : SmoothLift} (p : BasePath φ ψ) (A s : ℝ) :
    ∃ B : ℝ, ∃ Q : CentralPath (φ,A) (ψ,B), Q.length s = p.length s := by
  induction p generalizing A with
  | nil => exact ⟨A,.nil _,rfl⟩
  | step l tail IH =>
    let h := l.horizontal A
    obtain ⟨B,Q,hQ⟩ := IH (h.A l.duration)
    refine ⟨B, ?_⟩
    have H : h.start = (l.lift 0,A) := by simp [h,CentralLeg.start,BaseLeg.horizontal]
    have Z : h.finish = (l.lift l.duration,h.A l.duration) := rfl
    let P : CentralPath h.start (_,B) := .step h (Z.symm ▸ Q)
    refine ⟨H ▸ P,?_⟩
    have hP : P.length s = l.length s + tail.length s := by
      change h.length s + ((Z.symm ▸ Q) : CentralPath h.finish (_,B)).length s = _
      rw [CentralPath.cast_start_length Z.symm, hQ, l.horizontal_sameLength A s]
    rw [CentralPath.cast_start_length H]
    exact hP

def CenterPoint.translate (z : CenterPoint) (ψ : SmoothLift) (B : ℝ) : CenterPoint :=
  (z.1.rightComp ψ,z.2 + bottCocycle z.1 ψ + B)

def CentralLeg.shift (p : CentralLeg) (B : ℝ) : CentralLeg where
  base := p.base
  A t := p.A t + B
  At := p.At
  center_cont := p.center_cont.add continuousOn_const
  center_deriv_cont := p.center_deriv_cont
  center_deriv t ht := (p.center_deriv t ht).add_const B

theorem CentralLeg.shift_length (p : CentralLeg) (B s : ℝ) :
    (p.shift B).length s = p.length s := rfl

def CentralPath.translate {a b : CenterPoint} (ψ : SmoothLift) (B : ℝ) :
    CentralPath a b → CentralPath (a.translate ψ B) (b.translate ψ B)
  | .nil _ => .nil _
  | .step l tail => .step ((l.compRight ψ).shift B) (tail.translate ψ B)

theorem CentralPath.translate_length {a b : CenterPoint} (P : CentralPath a b)
    (ψ : SmoothLift) (B s : ℝ) : (P.translate ψ B).length s = P.length s := by
  induction P with
  | nil => rfl
  | step l tail IH =>
    change ((l.compRight ψ).shift B).length s + (tail.translate ψ B).length s =
      l.length s + tail.length s
    rw [IH,CentralLeg.shift_length,CentralLeg.right_sameLength]

def baseDistance (s : ℝ) (a b : SmoothLift) : ℝ≥0∞ :=
  ⨅ p : BasePath a b, p.length s

def bottDistance (s : ℝ) (a b : CenterPoint) : ℝ≥0∞ :=
  ⨅ p : CentralPath a b, p.length s

theorem baseDistance_le_bottDistance (s : ℝ) (a b : CenterPoint) :
    baseDistance s a.1 b.1 ≤ bottDistance s a b := by
  apply le_iInf
  intro p
  exact (iInf_le _ p.project).trans (p.project_le s)

#print axioms BasePath.horizontalLift
#print axioms CentralPath.translate_length
#print axioms baseDistance_le_bottDistance
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set
open scoped ENNReal

def CentralPath.castEnds {a a' b b' : CenterPoint} (ha : a = a') (hb : b = b') :
    CentralPath a b → CentralPath a' b' := by
  cases ha; cases hb; exact id

theorem CentralPath.castEnds_length {a a' b b' : CenterPoint} (ha : a = a') (hb : b = b')
    (P : CentralPath a b) (s : ℝ) :
    (P.castEnds ha hb).length s = P.length s := by cases ha; cases hb; rfl

def CentralLeg.singleton (p : CentralLeg) : CentralPath p.start p.finish :=
  .step p (.nil _)

theorem CentralLeg.singleton_length (p : CentralLeg) (s : ℝ) :
    p.singleton.length s = p.length s := by simp [CentralLeg.singleton,CentralPath.length]

theorem CentralLeg.reverse_start (p : CentralLeg) : p.reverse.start = p.finish := by
  simp [CentralLeg.start,CentralLeg.finish,CentralLeg.reverse,BaseLeg.reverse]

theorem CentralLeg.reverse_finish (p : CentralLeg) : p.reverse.finish = p.start := by
  simp [CentralLeg.start,CentralLeg.finish,CentralLeg.reverse,BaseLeg.reverse]

def CentralPath.reverse {a b : CenterPoint} : CentralPath a b → CentralPath b a
  | .nil _ => .nil _
  | .step l tail => tail.reverse.append
      (l.reverse.singleton.castEnds l.reverse_start l.reverse_finish)

theorem CentralPath.reverse_length {a b : CenterPoint} (P : CentralPath a b) (s : ℝ) :
    P.reverse.length s = P.length s := by
  induction P with
  | nil => rfl
  | step l tail IH =>
    simp [CentralPath.reverse, CentralPath.append_length, CentralPath.castEnds_length,
      CentralPath.length, CentralLeg.singleton_length, CentralLeg.right_sameLength,
      CentralLeg.reverse_sameLength, IH,add_comm]

def CentralPath.three (a b c : CentralLeg) (h₁ : a.finish = b.start) (h₂ : b.finish = c.start) :
    CentralPath a.start c.finish :=
  a.singleton.append
    ((b.singleton.append (c.singleton.castEnds h₂.symm rfl)).castEnds h₁.symm rfl)

theorem CentralPath.three_length (a b c : CentralLeg) (h₁ : a.finish = b.start)
    (h₂ : b.finish = c.start) (s : ℝ) :
    (CentralPath.three a b c h₁ h₂).length s = a.length s+b.length s+c.length s := by
  simp [CentralPath.three,CentralPath.append_length,CentralPath.castEnds_length,CentralLeg.singleton_length,
    add_assoc]

#print axioms CentralPath.reverse_length
#print axioms CentralPath.three_length
end VirasoroDistance
end
