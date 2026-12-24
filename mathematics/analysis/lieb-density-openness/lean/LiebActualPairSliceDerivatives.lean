import LiebActualTwoCoordinateDerivative

/-! The abstract two-coordinate derivative is applied to the actual Cartesian
configuration graph, using the literal pair-insertion map. No full Fréchet
differentiability assumption is added to the graph's coordinate hypotheses. -/
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "Y" => (Fin n→E)
local notation "Z" => (Fin d→ℝ)
local notation "R" => (ℝ×(Z×(Z×Y)))
local notation "I" => (Fin (n+2)×Fin (d+1))

def actualPairInsertion (j : Fin (d+1)) (z0 z1 : Z) (y : Y) (a : ℝ×ℝ) : X :=
  Fin.cons (j.insertNth a.1 z0) (Fin.cons (j.insertNth a.2 z1) y)

theorem actual_pair_insertion_continuous (j : Fin (d+1)) (z0 z1 : Z) (y : Y) :
    Continuous (actualPairInsertion j z0 z1 y) := by
  apply continuous_pi
  refine Fin.cases ?_ (fun i=>?_ )
  · apply continuous_pi
    intro k
    by_cases h : k=j
    · subst k; simpa only [actualPairInsertion,Fin.cons_zero,Fin.insertNth_apply_same] using continuous_fst
    · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
      rw [←hl]
      simpa only [actualPairInsertion,Fin.cons_zero,Fin.insertNth_apply_succAbove] using (continuous_const : Continuous (fun _ : ℝ×ℝ=>z0 l))
  · refine Fin.cases ?_ (fun i=>?_) i
    · apply continuous_pi
      intro k
      by_cases h : k=j
      · subst k; simpa only [actualPairInsertion,Fin.cons_succ,Fin.cons_zero,Fin.insertNth_apply_same] using continuous_snd
      · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
        rw [←hl]
        simpa only [actualPairInsertion,Fin.cons_succ,Fin.cons_zero,Fin.insertNth_apply_succAbove] using (continuous_const : Continuous (fun _ : ℝ×ℝ=>z1 l))
    · simpa only [actualPairInsertion,Fin.cons_succ] using (continuous_const : Continuous (fun _ : ℝ×ℝ=>y i))

theorem actual_pair_insertion_replace_first (j : Fin (d+1)) (z0 z1 : Z) (y : Y) (a b : ℝ) :
    (0:Fin (n+2)).insertNth (j.insertNth a z0) ((0:Fin (n+2)).removeNth (actualPairInsertion j z0 z1 y (0,b))) =
      actualPairInsertion j z0 z1 y (a,b) := by
  ext i k
  refine Fin.cases ?_ (fun i=>?_) i <;> simp [actualPairInsertion,Fin.insertNth_zero,Fin.removeNth_zero]

theorem actual_pair_insertion_replace_second (j : Fin (d+1)) (z0 z1 : Z) (y : Y) (a b : ℝ) :
    (1:Fin (n+2)).insertNth (j.insertNth b z1) ((1:Fin (n+2)).removeNth (actualPairInsertion j z0 z1 y (a,0))) =
      actualPairInsertion j z0 z1 y (a,b) := by
  ext i k
  by_cases h : i=1
  · subst i; rw [Fin.insertNth_apply_same]; rfl
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
    rw [←hl,Fin.insertNth_apply_succAbove]
    change actualPairInsertion j z0 z1 y (a,0) _ k=actualPairInsertion j z0 z1 y (a,b) _ k
    have hx (i : Fin (n+2)) (hi : i≠1) :
        actualPairInsertion j z0 z1 y (a,0) i k=actualPairInsertion j z0 z1 y (a,b) i k := by
      revert hi
      refine Fin.cases ?_ (fun i=>?_) i
      · intro _; rfl
      · refine Fin.cases ?_ (fun i=>?_) i
        · intro hi; exact (hi rfl).elim
        · intro _; rfl
    exact hx _ (Fin.succAbove_ne (1:Fin (n+2)) l)

theorem actual_pair_slice_graph_derivative (F : ActualPhysicalConfigApprox (n+1) d H)
    (k : ℕ) (j : Fin (d+1)) (c : ℝ) (z0 z1 : Z) (y : Y) (t : ℝ) :
    HasDerivAt (fun s=>F.approx k (actualPhysicalPairSlice j (s,c,z0,z1,y)))
      (F.approxJet k (0,j) (actualPhysicalPairSlice j (t,c,z0,z1,y))-
        F.approxJet k (1,j) (actualPhysicalPairSlice j (t,c,z0,z1,y))) t := by
  let q := actualPairInsertion j z0 z1 y
  let g := F.approx k ∘ q
  let D₁ := F.approxJet k (0,j) ∘ q
  let D₂ := F.approxJet k (1,j) ∘ q
  have hq := actual_pair_insertion_continuous j z0 z1 y
  have h1 (a b : ℝ) : HasDerivAt (fun z=>g (z,b)) (D₁ (a,b)) a := by
    let ytail : Fin (n+1)→E := (0:Fin (n+2)).removeNth (q (0,b))
    have h := F.approxDerivative k (0,j) ytail z0 a
    simp only [ytail,q,actual_pair_insertion_replace_first j z0 z1 y] at h
    exact h
  have h2 (a b : ℝ) : HasDerivAt (fun z=>g (a,z)) (D₂ (a,b)) b := by
    let ytail : Fin (n+1)→E := (1:Fin (n+2)).removeNth (q (a,0))
    have h := F.approxDerivative k (1,j) ytail z1 b
    simp only [ytail,q,actual_pair_insertion_replace_second j z0 z1 y] at h
    exact h
  have h := actual_two_coordinate_relative_derivative g D₁ D₂ h1 h2
    ((F.approxJetContinuous k _).comp hq) ((F.approxJetContinuous k _).comp hq) c t
  simpa only [g,D₁,D₂,q,Function.comp_apply,actualPairInsertion,actual_physical_pair_slice_apply] using h

#print axioms actual_pair_insertion_continuous
#print axioms actual_pair_insertion_replace_first
#print axioms actual_pair_insertion_replace_second
#print axioms actual_pair_slice_graph_derivative
end LiebFiniteSpinSewing
