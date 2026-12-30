import ASEP1DAmbientWeakShiftTelescope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def finiteCoordEvent (A:Set (ℤ→ℕ)):Prop:=∃F:Finset ℤ,∀x y:ℤ→ℕ,(∀i∈F,x i=y i)→(x∈A↔y∈A)
theorem finiteCoordEvent_empty:finiteCoordEvent ∅:=⟨∅,fun _ _ _=>Iff.rfl⟩
theorem finiteCoordEvent_compl (A:Set (ℤ→ℕ))(h:finiteCoordEvent A):finiteCoordEvent Aᶜ:=by
  obtain ⟨F,hF⟩:=h
  exact ⟨F,fun x y H=>not_congr (hF x y H)⟩
theorem finiteCoordEvent_union (A B:Set (ℤ→ℕ))(hA:finiteCoordEvent A)(hB:finiteCoordEvent B):finiteCoordEvent (A∪B):=by
  obtain ⟨F,hF⟩:=hA
  obtain ⟨G,hG⟩:=hB
  refine ⟨F∪G,fun x y H=>?_⟩
  exact or_congr (hF x y (fun i hi=>H i (Finset.mem_union_left _ hi))) (hG x y (fun i hi=>H i (Finset.mem_union_right _ hi)))
theorem finiteCoordEvent_of_measurableCylinder (A:Set (ℤ→ℕ))(hA:A∈measurableCylinders (fun _:ℤ=>ℕ)):finiteCoordEvent A:=by
  obtain ⟨s,C,hC,rfl⟩:=(mem_measurableCylinders A).mp hA
  refine ⟨s,fun x y h=>?_⟩
  rw [mem_cylinder,mem_cylinder]
  rw [show s.restrict x=s.restrict y from funext fun i=>h i i.property]
def finiteCoordApprox (μ:Measure (ℤ→ℕ)) (A:Set (ℤ→ℕ)):Prop:=
  ∀ε:ℝ,0<ε→∃B:Set (ℤ→ℕ),MeasurableSet B∧finiteCoordEvent B∧μ.real (symmDiff A B)<ε
theorem finiteCoordApprox_of_event (μ:Measure (ℤ→ℕ)) (A:Set (ℤ→ℕ)) (hM:MeasurableSet A) (hA:finiteCoordEvent A):finiteCoordApprox μ A:=by
  intro ε hε
  exact ⟨A,hM,hA,by simpa [Measure.real] using hε⟩
theorem finiteCoordApprox_compl (μ:Measure (ℤ→ℕ)) (A:Set (ℤ→ℕ)) (h:finiteCoordApprox μ A):finiteCoordApprox μ Aᶜ:=by
  intro ε hε
  obtain ⟨B,hB,hF,hE⟩:=h ε hε
  refine ⟨Bᶜ,hB.compl,finiteCoordEvent_compl B hF,?_⟩
  have E:symmDiff Aᶜ Bᶜ=symmDiff A B:=by ext x;simp [symmDiff_def];tauto
  rwa [E]
theorem finiteCoordApprox_union (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (A B:Set (ℤ→ℕ)) (hA:finiteCoordApprox μ A) (hB:finiteCoordApprox μ B):finiteCoordApprox μ (A∪B):=by
  intro ε hε
  obtain ⟨X,hX,hXF,hAX⟩:=hA (ε/2) (by positivity)
  obtain ⟨Y,hY,hYF,hBY⟩:=hB (ε/2) (by positivity)
  refine ⟨X∪Y,hX.union hY,finiteCoordEvent_union X Y hXF hYF,?_⟩
  have E:symmDiff (A∪B) (X∪Y)⊆symmDiff A X∪symmDiff B Y:=by intro x hx;simp [symmDiff_def] at hx ⊢;tauto
  have H:μ.real (symmDiff (A∪B) (X∪Y))≤μ.real (symmDiff A X)+μ.real (symmDiff B Y):=by
    unfold Measure.real
    rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by simp [measure_ne_top]) ((measure_mono E).trans (measure_union_le _ _))
  linarith
theorem finiteCoordApprox_finiteUnion (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (A:ℕ→Set (ℤ→ℕ)) (hA:∀i,finiteCoordApprox μ (A i)) (n:ℕ):
    finiteCoordApprox μ (⋃i∈Finset.range n,A i):=by
  induction n with
  | zero=>simpa using finiteCoordApprox_of_event μ ∅ MeasurableSet.empty finiteCoordEvent_empty
  | succ n ih=>
    have E:(⋃i∈Finset.range (n+1),A i)= (⋃i∈Finset.range n,A i)∪A n:=by
      ext x
      simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_range]
      constructor
      · rintro ⟨i,hi,hx⟩
        by_cases hn:i=n
        · exact Or.inr (hn ▸ hx)
        · exact Or.inl ⟨i,by omega,hx⟩
      · rintro (⟨i,hi,hx⟩|hx)
        · exact ⟨i,by omega,hx⟩
        · exact ⟨n,by omega,hx⟩
    rw [E]
    exact finiteCoordApprox_union μ _ _ ih (hA n)
#print axioms finiteCoordEvent_union
#print axioms finiteCoordEvent_of_measurableCylinder
#print axioms finiteCoordApprox_of_event
#print axioms finiteCoordApprox_compl
#print axioms finiteCoordApprox_union
#print axioms finiteCoordApprox_finiteUnion
end
end ASEP1D
