import VBAutonomous
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

def vbAppend {a b c : SmoothLift} : BasePath a b→BasePath b c→BasePath a c
  | .nil _,q=>q
  | .step l p,q=>.step l (vbAppend p q)

theorem vb_append_smooth {a b c : SmoothLift} {p : BasePath a b} {q : BasePath b c}
    (hp : p.JointSmooth) (hq : q.JointSmooth) : (vbAppend p q).JointSmooth := by
  induction p with
  | nil => exact hq
  | step l p ih => exact ⟨hp.1,ih hp.2 hq⟩

theorem vb_append_length {a b c : SmoothLift} (p : BasePath a b) (q : BasePath b c) (s : ℝ) :
    (vbAppend p q).length s=p.length s+q.length s := by
  induction p with
  | nil => simp [vbAppend,BasePath.length]
  | step l p ih => simp [vbAppend,BasePath.length,ih,add_assoc]

theorem vb_distance_triangle (s : ℝ) (a b c : SmoothLift) :
    smoothBaseDistance s a c≤smoothBaseDistance s a b+smoothBaseDistance s b c := by
  unfold smoothBaseDistance
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro p
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro q
  exact (iInf_le _ ⟨vbAppend p.val q.val,vb_append_smooth p.property q.property⟩).trans_eq (vb_append_length p.val q.val s)

def vbRight {a b : SmoothLift} (p : BasePath a b) (g : SmoothLift) : BasePath (a.rightComp g) (b.rightComp g) :=
  match p with
  | .nil _=>.nil _
  | .step l q=>.step (l.compRight g) (vbRight q g)

theorem vb_right_smooth {a b : SmoothLift} {p : BasePath a b} (hp : p.JointSmooth) (g : SmoothLift) :
    (vbRight p g).JointSmooth := by
  induction p with
  | nil=>trivial
  | step l p ih=>exact ⟨hp.1.right g,ih hp.2⟩

theorem vb_right_length {a b : SmoothLift} (p : BasePath a b) (g : SmoothLift) (s : ℝ) :
    (vbRight p g).length s=p.length s := by
  induction p with
  | nil=>rfl
  | step l p ih=>
    change (l.compRight g).length s+(vbRight p g).length s=l.length s+p.length s
    rw [ih]
    congr 1
    unfold BaseLeg.length
    apply lintegral_congr
    intro t
    unfold BaseLeg.baseSpeed
    rw [l.right_euler g]

theorem vb_distance_right_le (s : ℝ) (a b g : SmoothLift) :
    smoothBaseDistance s (a.rightComp g) (b.rightComp g)≤smoothBaseDistance s a b := by
  unfold smoothBaseDistance
  apply le_iInf
  intro p
  exact (iInf_le _ ⟨vbRight p.val g,vb_right_smooth p.property g⟩).trans_eq (vb_right_length p.val g s)

theorem vb_right_zero (s : ℝ) (a g : SmoothLift) (ha : smoothBaseDistance s SmoothLift.idLift a=0) :
    smoothBaseDistance s g (a.rightComp g)=0 := by
  have H := vb_distance_right_le s SmoothLift.idLift a g
  rw [SmoothLift.id_rightComp,ha] at H
  exact le_antisymm H bot_le

theorem vb_distance_self (s : ℝ) (a : SmoothLift) : smoothBaseDistance s a a=0 :=
  le_antisymm (iInf_le (fun p : {p : BasePath a a // p.JointSmooth}=>p.val.length s) ⟨BasePath.nil a,trivial⟩) bot_le

#print axioms vb_distance_triangle
#print axioms vb_distance_right_le
#print axioms vb_right_zero
end VirasoroFull
