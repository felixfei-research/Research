import ASEP1DAbsoluteMarkedTagSwap
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1600000
def absoluteMarkedBoundedStep (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (s t:AbsoluteMarkedState):Prop:=
  ∃u v:ℤ,|u|≤B∧|v|≤B∧generatingEdge S p u v∧s.2 u=true∧s.2 v=false∧s.2 s.1=true∧
    t.1=(if s.1=u then v else s.1)∧t.2=s.2 ∘ Equiv.swap u v
inductive AbsoluteMarkedBoundedPath (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ):ℕ→AbsoluteMarkedState→AbsoluteMarkedState→Prop
  | nil (s:AbsoluteMarkedState):AbsoluteMarkedBoundedPath S p B 0 s s
  | cons {n:ℕ} {s t w:AbsoluteMarkedState}:absoluteMarkedBoundedStep S p B s t→AbsoluteMarkedBoundedPath S p B n t w→AbsoluteMarkedBoundedPath S p B (n+1) s w
def AbsoluteMarkedBounded (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (N:ℕ) (s t:AbsoluteMarkedState):Prop:=
  ∃n≤N,AbsoluteMarkedBoundedPath S p B n s t
theorem absoluteMarkedBounded_refl (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (N:ℕ) (s:AbsoluteMarkedState):
    AbsoluteMarkedBounded S p B N s s:=⟨0,Nat.zero_le _,.nil _⟩
theorem absoluteMarkedBounded_single (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (s t:AbsoluteMarkedState)
    (H:absoluteMarkedBoundedStep S p B s t):AbsoluteMarkedBounded S p B 1 s t:=⟨1,le_rfl,.cons H (.nil _)⟩
theorem absoluteMarkedBoundedPath_widen (S:Finset ℤ) (p:ℤ→ℝ) {B C:ℤ} (hBC:B≤C) {n:ℕ} {s t:AbsoluteMarkedState}
    (H:AbsoluteMarkedBoundedPath S p B n s t):AbsoluteMarkedBoundedPath S p C n s t:=by
  induction H with
  | nil=>exact .nil _
  | cons he hp ih=>
    obtain ⟨u,v,hu,hv,hE,hU,hV,hS,hT,hη⟩:=he
    exact .cons ⟨u,v,hu.trans hBC,hv.trans hBC,hE,hU,hV,hS,hT,hη⟩ ih
theorem absoluteMarkedBounded_widen (S:Finset ℤ) (p:ℤ→ℝ) {B C:ℤ} {N M:ℕ} (hBC:B≤C) (hNM:N≤M) {s t:AbsoluteMarkedState}
    (H:AbsoluteMarkedBounded S p B N s t):AbsoluteMarkedBounded S p C M s t:=by
  obtain ⟨n,hn,h⟩:=H
  exact ⟨n,hn.trans hNM,absoluteMarkedBoundedPath_widen S p hBC h⟩
theorem absoluteMarkedBoundedPath_append (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) {n m:ℕ} {s t w:AbsoluteMarkedState}
    (H:AbsoluteMarkedBoundedPath S p B n s t) (J:AbsoluteMarkedBoundedPath S p B m t w):AbsoluteMarkedBoundedPath S p B (n+m) s w:=by
  induction H with
  | nil=>simpa using J
  | @cons n s t w he hp ih=>
    rw [show n+1+m=n+m+1 by omega]
    exact .cons he (ih J)
theorem absoluteMarkedBounded_append (S:Finset ℤ) (p:ℤ→ℝ) {B C:ℤ} {N M:ℕ} {s t w:AbsoluteMarkedState}
    (H:AbsoluteMarkedBounded S p B N s t) (J:AbsoluteMarkedBounded S p C M t w):
    AbsoluteMarkedBounded S p (max B C) (N+M) s w:=by
  obtain ⟨n,hn,h⟩:=H
  obtain ⟨m,hm,j⟩:=J
  exact ⟨n+m,by omega,absoluteMarkedBoundedPath_append S p _ (absoluteMarkedBoundedPath_widen S p (le_max_left _ _) h) (absoluteMarkedBoundedPath_widen S p (le_max_right _ _) j)⟩
#print axioms absoluteMarkedBounded_refl
#print axioms absoluteMarkedBounded_single
#print axioms absoluteMarkedBoundedPath_widen
#print axioms absoluteMarkedBounded_widen
#print axioms absoluteMarkedBoundedPath_append
#print axioms absoluteMarkedBounded_append
end
end ASEP1D
