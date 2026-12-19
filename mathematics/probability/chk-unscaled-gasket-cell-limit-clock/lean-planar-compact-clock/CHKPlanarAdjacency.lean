import CHKCapacityGeometry
namespace CHKClock
def pairNode (n m : ℕ) : ConeNode 2 := ![n,m]

theorem pairNode_displacement (n m p q : ℕ) :
    displacementSq (pairNode n m) (pairNode p q) =
      ((n:ℝ)-p)^2+((m:ℝ)-q)^2+((n:ℝ)-p)*((m:ℝ)-q) := by
  simp [displacementSq,height,Fin.sum_univ_two,pairNode]
  ring

def wedgeSteps (a b : ℤ) : Prop :=
   (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b= -1) ∨
   (a= -1 ∧ b=0) ∨ (a=0 ∧ b= -1) ∨ (a= -1 ∧ b=1)

theorem pairNode_unit_iff (n m p q : ℕ) :
    displacementSq (pairNode n m) (pairNode p q) = 1 ↔ wedgeSteps ((n:ℤ)-p) ((m:ℤ)-q) := by
  rw [pairNode_displacement]
  let a := ((n:ℤ)-p)
  let b := ((m:ℤ)-q)
  have X : ((a:ℝ)^2+(b:ℝ)^2+(a:ℝ)*(b:ℝ)=1) ↔
      ((n:ℝ)-p)^2+((m:ℝ)-q)^2+((n:ℝ)-p)*((m:ℝ)-q)=1 := by
    push_cast [a,b]
    rfl
  rw [← X]
  constructor
  · intro he
    have ha : 3*(a:ℝ)^2 ≤ 4 := by nlinarith only [he,sq_nonneg ((a:ℝ)+2*(b:ℝ))]
    have hb : 3*(b:ℝ)^2 ≤ 4 := by nlinarith only [he,sq_nonneg (2*(a:ℝ)+(b:ℝ))]
    have hbound (z : ℤ) (hz : 3*(z:ℝ)^2≤4) : -1≤z ∧ z≤1 := by
      constructor
      · by_contra! hn
        have hh : z≤ -2 := by omega
        have hr : (z:ℝ)≤ -2 := by exact_mod_cast hh
        nlinarith only [hz,hr,sq_nonneg ((z:ℝ)+2)]
      · by_contra! hn
        have hh : 2≤z := by omega
        have hr : (2:ℝ)≤z := by exact_mod_cast hh
        nlinarith only [hz,hr,sq_nonneg ((z:ℝ)-2)]
    obtain ⟨ha1,ha2⟩ := hbound a ha
    obtain ⟨hb1,hb2⟩ := hbound b hb
    change wedgeSteps a b
    interval_cases a <;> interval_cases b <;> norm_num [wedgeSteps] at *
  · change wedgeSteps a b → _
    rintro (⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩) <;>
      norm_num [h1,h2]
end CHKClock
