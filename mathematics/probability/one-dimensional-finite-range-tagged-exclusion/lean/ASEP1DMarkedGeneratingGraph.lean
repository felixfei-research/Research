import ASEP1DHeightOffCharacteristicL2Limit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def generatingEdge (S:Finset ℤ) (p:ℤ→ℝ) (x y:ℤ):Prop:=x≠y∧labSignedPositive S p (y-x)
def generatingAvoidEdge (S:Finset ℤ) (p:ℤ→ℝ) (q x y:ℤ):Prop:=x≠q∧y≠q∧generatingEdge S p x y
theorem generatingEdge_symm (S:Finset ℤ) (p:ℤ→ℝ):Symmetric (generatingEdge S p):=by
  intro x y h
  refine ⟨h.1.symm,?_⟩
  rw [show x-y= -(y-x) by ring,labSignedPositive_neg]
  exact h.2
theorem generatingAvoidEdge_symm (S:Finset ℤ) (p:ℤ→ℝ) (q:ℤ):Symmetric (generatingAvoidEdge S p q):=by
  intro x y h
  exact ⟨h.2.1,h.1,generatingEdge_symm S p h.2.2⟩
theorem generatingEdge_connected (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (x y:ℤ):
    ReflTransGen (generatingEdge S p) x y:=by
  have H(z:ℤ)(hz:z∈AddSubgroup.closure (labPositiveSteps S p)):∀x:ℤ,ReflTransGen (generatingEdge S p) x (x+z):=by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz=>
      intro x
      by_cases h:z=0
      · subst z;simpa using (ReflTransGen.refl (r:=generatingEdge S p) (a:=x))
      · exact ReflTransGen.single ⟨by omega,by simpa using (Or.inl hz:labSignedPositive S p z)⟩
    | zero=>intro x;simpa using (ReflTransGen.refl (r:=generatingEdge S p) (a:=x))
    | add a b ha hb ia ib=>
      intro x
      exact (ia x).trans (by simpa [add_assoc] using ib (x+a))
    | neg a ha ia=>
      intro x
      have J:=ia (x-a)
      have E:x-a+a=x:=by ring
      rw [E] at J
      simpa [sub_eq_add_neg] using (ReflTransGen.symmetric (generatingEdge_symm S p) J)
  have hz:y-x∈AddSubgroup.closure (labPositiveSteps S p):=by rw [hgen];trivial
  convert H (y-x) hz x using 1 <;> ring
theorem generatingAvoid_neighborConnected (S:Finset ℤ) (p:ℤ→ℝ) (q x y:ℤ)
    (hx:generatingEdge S p q x) (hy:generatingEdge S p q y)
    (hthird:∀a:ℤ,a≠0→labSignedPositive S p a→∃b:ℤ,b≠0∧b≠a∧b≠ -a∧labSignedPositive S p b):
    ReflTransGen (generatingAvoidEdge S p q) x y:=by
  let a:=x-q
  let b:=y-q
  have ha:a≠0:=by unfold a;have H:=hx.1;omega
  have hb:b≠0:=by unfold b;have H:=hy.1;omega
  have hA:labSignedPositive S p a:=hx.2
  have hB:labSignedPositive S p b:=hy.2
  by_cases hab:x=y
  · subst y;exact ReflTransGen.refl
  by_cases hs:a+b=0
  · obtain ⟨c,hc,hca,hcna,hC⟩:=hthird a ha hA
    have he₁:generatingAvoidEdge S p q x (x+c):=by
      refine ⟨hx.1.symm,?_,?_,?_⟩
      · unfold a at hcna;omega
      · omega
      · simpa using hC
    have he₂:generatingAvoidEdge S p q (x+c) (q+c):=by
      refine ⟨he₁.2.1,by omega,by omega,?_⟩
      rw [show q+c-(x+c)= -a by unfold a;ring,labSignedPositive_neg]
      exact hA
    have he₃:generatingAvoidEdge S p q (q+c) (y+c):=by
      refine ⟨by omega,?_,by omega,?_⟩
      · unfold a b at hs;unfold a at hca;omega
      · rwa [show y+c-(q+c)=b by unfold b;ring]
    have he₄:generatingAvoidEdge S p q (y+c) y:=by
      refine ⟨he₃.2.1,hy.1.symm,by omega,?_⟩
      rw [show y-(y+c)= -c by ring,labSignedPositive_neg]
      exact hC
    exact (((ReflTransGen.single he₁).tail he₂).tail he₃).tail he₄
  · have he₁:generatingAvoidEdge S p q x (x+b):=by
      refine ⟨hx.1.symm,?_,by omega,?_⟩
      · unfold a b at hs;unfold b;omega
      · simpa using hB
    have he₂:generatingAvoidEdge S p q (x+b) y:=by
      refine ⟨he₁.2.1,hy.1.symm,?_,?_⟩
      · unfold a at ha;unfold b;omega
      · rw [show y-(x+b)= -a by unfold a b;ring,labSignedPositive_neg]
        exact hA
    exact (ReflTransGen.single he₁).tail he₂
#print axioms generatingEdge_symm
#print axioms generatingAvoidEdge_symm
#print axioms generatingEdge_connected
#print axioms generatingAvoid_neighborConnected
end
end ASEP1D
