import IwaniecActualTransverseEnergyLimit

/-! Homogeneous degree in the actual coefficient model. Every coordinate
of each exact and coexact field outside the target degree vanishes.
This includes all transverse error terms, not just the planar leading term. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

def ActualExteriorDegree (k : ℕ) (u : ActualExteriorSpace d) : Prop :=
  ∀ S : Finset d,S.card≠k→u S=0

theorem actual_exterior_basis_degree (S : Finset d) :
    ActualExteriorDegree S.card (actualExteriorBasis S) := by
  intro T hT
  have hn : T≠S := fun he=>hT (congrArg Finset.card he)
  simp [actualExteriorBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,hn]

theorem actual_exterior_degree_smul (k : ℕ) (u : ActualExteriorSpace d) (h : ActualExteriorDegree k u) (a : ℝ) :
    ActualExteriorDegree k (a • u) := by
  intro S hs
  rw [PiLp.smul_apply,h S hs,smul_zero]

theorem actual_exterior_degree_wedge (k : ℕ) (i : d) (u : ActualExteriorSpace d)
    (h : ActualExteriorDegree k u) :
    ActualExteriorDegree (k+1) (actualExteriorWedge i u) := by
  intro S hs
  rw [actual_wedge_coordinate]
  by_cases hi : i∈S
  · rw [if_pos hi]
    have hn : (S.erase i).card≠k := by
      intro he
      exact hs (by rw [←Finset.card_erase_add_one hi,he])
    rw [h _ hn,mul_zero]
  · rw [if_neg hi]

theorem actual_exterior_degree_contraction (k : ℕ) (i : d) (u : ActualExteriorSpace d)
    (h : ActualExteriorDegree (k+1) u) :
    ActualExteriorDegree k ((actualExteriorWedge i).adjoint u) := by
  intro S hs
  rw [actual_contraction_coordinate]
  by_cases hi : i∈S
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hn : (insert i S).card≠k+1 := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    rw [h _ hn,mul_zero]

theorem actual_exterior_degree_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι→ActualExteriorSpace d)
    (h : ∀ i∈s,ActualExteriorDegree k (f i)) :
    ActualExteriorDegree k (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ActualExteriorDegree]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro S hs
    rw [PiLp.add_apply,h i (Finset.mem_insert_self _ _) S hs,
      ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)) S hs,add_zero]

theorem actual_mixed_primitive_degree (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ) (E : ActualExteriorSpace (Fin (2+m)))
    (k : ℕ) (hE : ActualExteriorDegree k E) :
    (∀ x,ActualExteriorDegree k ((actualMixedPrimitive m A B E).value x)) ∧
      ∀ j x,ActualExteriorDegree k ((actualMixedPrimitive m A B E).jet j x) := by
  exact ⟨fun x=>actual_exterior_degree_smul k E hE _,
    fun j x=>actual_exterior_degree_smul k E hE _⟩

theorem actual_transverse_primitive_and_field_degree (m r : ℕ) (hr : r≤m) (ε p L : ℝ)
    (hε : 0<ε) (hL : 0<L) :
    let F := actualTransverseLowerU m r hr ε p L hε hL
    let G := actualTransverseLowerV m r hr ε p L hε hL
    (∀ x,ActualExteriorDegree r (F.value x)) ∧
    (∀ x,ActualExteriorDegree (r+2) (G.value x)) ∧
    (∀ x,ActualExteriorDegree (r+1) (actualEuclideanExteriorContinuous actualExteriorWedge F x)) ∧
    (∀ x,ActualExteriorDegree (r+1) (actualEuclideanExteriorContinuous (fun a=>(actualExteriorWedge a).adjoint) G x)) := by
  dsimp only
  let W := actualTransverseDegreeSet m r hr
  let W' := insert (Fin.castAdd m 0) (insert (Fin.castAdd m 1) W)
  have hW : ActualExteriorDegree r (actualExteriorBasis W) := by
    have h := actual_exterior_basis_degree W
    rw [actual_transverse_degree_card] at h
    exact h
  have hW' : ActualExteriorDegree (r+2) (actualExteriorBasis W') := by
    have h := actual_exterior_basis_degree W'
    have he : W'.card=r+2 := (actual_transverse_degree_planes m r hr).2.2.2.2
    rwa [he] at h
  let F := actualTransverseLowerU m r hr ε p L hε hL
  let G := actualTransverseLowerV m r hr ε p L hε hL
  have hF := actual_mixed_primitive_degree m (actualPlanarScalarU ε p hε) (actualEuclideanCutoff L hL)
    (actualExteriorBasis W) r hW
  have hG := actual_mixed_primitive_degree m (actualPlanarScalarV ε p hε) (actualEuclideanCutoff L hL)
    (actualExteriorBasis W') (r+2) hW'
  refine ⟨hF.1,hG.1,fun x=>?_,fun x=>?_⟩
  · change ActualExteriorDegree (r+1) (∑ j,actualExteriorWedge j (F.jet j x))
    exact actual_exterior_degree_sum Finset.univ _ _ fun j _=>actual_exterior_degree_wedge r j _ (hF.2 j x)
  · change ActualExteriorDegree (r+1) (∑ j,(actualExteriorWedge j).adjoint (G.jet j x))
    exact actual_exterior_degree_sum Finset.univ _ _ fun j _=>actual_exterior_degree_contraction (r+1) j _ (hG.2 j x)

#print axioms IwaniecMartin.actual_exterior_basis_degree
#print axioms IwaniecMartin.actual_exterior_degree_wedge
#print axioms IwaniecMartin.actual_exterior_degree_contraction
#print axioms IwaniecMartin.actual_exterior_degree_sum
#print axioms IwaniecMartin.actual_transverse_primitive_and_field_degree
end IwaniecMartin
