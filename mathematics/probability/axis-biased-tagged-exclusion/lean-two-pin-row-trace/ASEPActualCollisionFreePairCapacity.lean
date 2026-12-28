import ASEPActualFourDimensionalCapacity
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
abbrev Site := ℤ × ℤ
abbrev PairSite := Site × Site

def sign (a b:ℤ) : ℤ := if a≤b then -1 else 1

def pos (a b:Site) (z:X4) : PairSite :=
  ((a.1+sign a.1 b.1*z 0, a.2+sign a.2 b.2*z 1),
   (b.1-sign a.1 b.1*z 2, b.2-sign a.2 b.2*z 3))

theorem pos0 (a b:Site) : pos a b 0=(a,b) := by simp [pos]

theorem sign_cases (a b:ℤ) : sign a b= -1 ∨ sign a b=1 := by unfold sign; split <;> simp

theorem separatedCoord (a b:ℤ) (x y:ℕ) (h:a≠b) :
    a+sign a b*x ≠ b-sign a b*y := by
  unfold sign
  split <;> omega

theorem pos_distinct (a b:Site) (h:a≠b) (z:X4) : (pos a b z).1≠(pos a b z).2 := by
  intro he
  apply h
  apply Prod.ext
  · by_contra hc
    exact separatedCoord a.1 b.1 (z 0) (z 2) hc (congrArg Prod.fst he)
  · by_contra hc
    exact separatedCoord a.2 b.2 (z 1) (z 3) hc (congrArg Prod.snd he)

theorem pos_inj (a b:Site) : Function.Injective (pos a b) := by
  intro x y h
  funext i
  have h₀ := congrArg (fun p:PairSite=>p.1.1) h
  have h₁ := congrArg (fun p:PairSite=>p.1.2) h
  have h₂ := congrArg (fun p:PairSite=>p.2.1) h
  have h₃ := congrArg (fun p:PairSite=>p.2.2) h
  simp only [pos] at h₀ h₁ h₂ h₃
  fin_cases i
  · change x 0=y 0
    rcases sign_cases a.1 b.1 with hs|hs <;> rw [hs] at h₀ <;> omega
  · change x 1=y 1
    rcases sign_cases a.2 b.2 with hs|hs <;> rw [hs] at h₁ <;> omega
  · change x 2=y 2
    rcases sign_cases a.1 b.1 with hs|hs <;> rw [hs] at h₂ <;> omega
  · change x 3=y 3
    rcases sign_cases a.2 b.2 with hs|hs <;> rw [hs] at h₃ <;> omega

def neighbor (x y:Site) : Prop :=
  (x.1=y.1 ∧ |x.2-y.2|=1) ∨ (x.2=y.2 ∧ |x.1-y.1|=1)

def pairEdge (p q:PairSite) : Prop :=
  p.1≠p.2 ∧ q.1≠q.2 ∧
  ((p.1=q.1 ∧ neighbor p.2 q.2) ∨ (p.2=q.2 ∧ neighbor p.1 q.1))

theorem pos_edge (a b:Site) (h:a≠b) (z:X4) (i:Fin 4) :
    pairEdge (pos a b z) (pos a b (inc z i)) := by
  refine ⟨pos_distinct a b h z,pos_distinct a b h _,?_⟩
  fin_cases i
  · right; constructor
    · simp [pos,inc,Pi.add_apply,Pi.single_apply]
    · right; constructor
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases a.1 b.1 with hs|hs <;> rw [hs] <;> simp <;> omega
  · right; constructor
    · simp [pos,inc,Pi.add_apply,Pi.single_apply]
    · left; constructor
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases a.2 b.2 with hs|hs <;> rw [hs] <;> simp <;> omega
  · left; constructor
    · simp [pos,inc,Pi.add_apply,Pi.single_apply]
    · right; constructor
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases a.1 b.1 with hs|hs <;> rw [hs] <;> simp <;> omega
  · left; constructor
    · simp [pos,inc,Pi.add_apply,Pi.single_apply]
    · left; constructor
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
      · simp [pos,inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases a.2 b.2 with hs|hs <;> rw [hs] <;> simp <;> omega

#print axioms pos_distinct
#print axioms pos_inj
#print axioms pos_edge
end
end ASEPTwoPin
