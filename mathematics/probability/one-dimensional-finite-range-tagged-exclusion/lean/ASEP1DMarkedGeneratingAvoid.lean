import ASEP1DMarkedGeneratingGraph
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem generatingThirdStep (S:Finset ℤ) (p:ℤ→ℝ)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b):
    ∀a:ℤ,a≠0→labSignedPositive S p a→∃b:ℤ,b≠0∧b≠a∧b≠ -a∧labSignedPositive S p b:=by
  obtain ⟨u,w,hu,hw,hwu,hwun,hU,hW⟩:=hdiv
  intro a ha hA
  by_cases H:u=a
  · subst u;exact ⟨w,hw,hwu,hwun,hW⟩
  by_cases H2:u= -a
  · exact ⟨w,hw,by omega,by omega,hW⟩
  · exact ⟨u,hu,H,H2,hU⟩
theorem generatingAvoid_connected (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (q x y:ℤ) (hx:x≠q) (hy:y≠q):
    ReflTransGen (generatingAvoidEdge S p q) x y:=by
  obtain ⟨a,b,ha,hb,hba,hban,hA,hB⟩:=hdiv
  let f:=fun z:ℤ=>if z=q then q+a else z
  have hfa:∀z:ℤ,f z≠q:=by intro z;unfold f;split <;> omega
  have hfixed:generatingEdge S p q (q+a):=⟨by omega,by simpa using hA⟩
  have hthird:=generatingThirdStep S p ⟨a,b,ha,hb,hba,hban,hA,hB⟩
  have H:=generatingEdge_connected S p hgen x y
  have J:ReflTransGen (generatingAvoidEdge S p q) (f x) (f y):=by
    clear hx hy
    induction H with
    | refl=>exact ReflTransGen.refl
    | @tail z w hz hw ih=>
      apply ih.trans
      by_cases hZ:z=q
      · subst z
        have hwq:w≠q:=hw.1.symm
        unfold f
        rw [if_pos rfl,if_neg hwq]
        exact generatingAvoid_neighborConnected S p q (q+a) w hfixed hw hthird
      · by_cases hW:w=q
        · subst w
          unfold f
          rw [if_pos rfl,if_neg hZ]
          exact generatingAvoid_neighborConnected S p q z (q+a) (generatingEdge_symm S p hw) hfixed hthird
        · unfold f
          rw [if_neg hZ,if_neg hW]
          exact ReflTransGen.single ⟨hZ,hW,hw⟩
  simpa [f,hx,hy] using J
#print axioms generatingThirdStep
#print axioms generatingAvoid_connected
end
end ASEP1D
