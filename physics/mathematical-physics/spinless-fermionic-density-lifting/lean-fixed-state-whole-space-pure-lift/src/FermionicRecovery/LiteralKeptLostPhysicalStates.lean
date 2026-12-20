import FermionicRecovery.ExactMaskedDeficit
import FermionicRecovery.RationalCollisionCutoff
import FermionicRecovery.ExactMinimumRatioMasks
import FermionicRecovery.ActualProductMaskWeakKinetic

/-!
# The actual kept state and lost fibers for density repair

The first gate is collision localization; the following finite gate list
is exactly the spectators' one-body cap. The kept state is independently
identified with the physical symmetric product of all one-body caps
times the literal collision cutoff. Thus its antisymmetry and vanishing
on the reservoir support are derived, rather than stipulated.
-/
open MeasureTheory Filter Set Function
open scoped BigOperators ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1250000

variable {d n : ℕ}

noncomputable def literalKeepGateList (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (j : ℕ)
    (X : PhysicalConfig d n) : ℝ :=
  if hj : j < n+1 then
    Fin.cases (rationalCollisionKeep δ X)
      (fun i => minimumKeep ε (a (X i.succ)) (b (X i.succ))) (⟨j,hj⟩ : Fin (n+1))
  else 1

noncomputable def literalLostGateList (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (j : ℕ)
    (X : PhysicalConfig d n) : ℝ :=
  if hj : j < n+1 then
    Fin.cases (rationalCollisionLost δ X)
      (fun i => minimumLost ε (a (X i.succ)) (b (X i.succ))) (⟨j,hj⟩ : Fin (n+1))
  else 0

theorem literal_gate_lists_exact_sq_partition
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (a b : PhysicalPoint d → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (j : ℕ) (X : PhysicalConfig d n) :
    (literalKeepGateList δ ε a b j X)^2+(literalLostGateList δ ε a b j X)^2 = 1 := by
  by_cases h : j < n+1
  · rw [literalKeepGateList,literalLostGateList,dif_pos h,dif_pos h]
    generalize (⟨j,h⟩ : Fin (n+1)) = k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact rationalCollision_exact_partition δ X
    · exact (literal_minimum_mask_square_identities hε hε₁ (ha _) (hb _)).1
  · simp only [literalKeepGateList,literalLostGateList,dif_neg h,one_pow,
      zero_pow (by decide : (2:ℕ)≠0),add_zero]

noncomputable def literalPhysicalKept
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (X : PhysicalConfig d n) : ℂ :=
  ((rationalCollisionKeep δ X * ∏ j, minimumKeep ε (a (X j)) (b (X j)) : ℝ):ℂ)*ψ X

noncomputable def literalPhysicalLost
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (j : ℕ) (X : PhysicalConfig d n) : ℂ :=
  ((√((n+1:ℕ):ℝ)*minimumKeep ε (a (X 0)) (b (X 0))*
    (∏ k ∈ Finset.range j, literalKeepGateList δ ε a b k X)*
    literalLostGateList δ ε a b j X : ℝ):ℂ)*ψ X

theorem literal_kept_gate_as_physical_product
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (X : PhysicalConfig d n) :
    minimumKeep ε (a (X 0)) (b (X 0))*(∏ k ∈ Finset.range (n+1), literalKeepGateList δ ε a b k X) =
    rationalCollisionKeep δ X*(∏ j, minimumKeep ε (a (X j)) (b (X j))) := by
  have hGate (j : Fin (n+1)) :
      literalKeepGateList δ ε a b j.val X =
        Fin.cases (rationalCollisionKeep δ X)
          (fun i => minimumKeep ε (a (X i.succ)) (b (X i.succ))) j := by
    simp only [literalKeepGateList,dif_pos j.isLt] <;> rfl
  rw [← Fin.prod_univ_eq_prod_range (fun k => literalKeepGateList δ ε a b k X) (n+1),
    Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [hGate,Fin.cases_zero,Fin.cases_succ]
  ring

theorem literal_physical_kept_antisymmetry
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (hA : complexSpinlessAntisymmetric ψ) :
    complexSpinlessAntisymmetric (literalPhysicalKept δ ε a b ψ) := by
  intro σ
  filter_upwards [hA σ] with X hX
  change literalPhysicalKept δ ε a b ψ (X ∘ σ) =
    ((Equiv.Perm.sign σ : ℤ):ℂ)*literalPhysicalKept δ ε a b ψ X
  have hM : (∏ j, minimumKeep ε (a ((X ∘ σ) j)) (b ((X ∘ σ) j))) =
      ∏ j, minimumKeep ε (a (X j)) (b (X j)) :=
    Equiv.prod_comp σ (fun j => minimumKeep ε (a (X j)) (b (X j)))
  unfold literalPhysicalKept
  rw [(rationalCollision_permutation δ X σ).1,hM,hX]
  ring

theorem literal_physical_kept_zero_on_actual_collision_ball
    {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (X : PhysicalConfig d n) (hD : collisionDistance X ≤ δ) :
    literalPhysicalKept δ ε a b ψ X = 0 := by
  unfold literalPhysicalKept
  rw [(rationalCollision_gates_inner hδ X hD).1,zero_mul,Complex.ofReal_zero,zero_mul]

theorem literal_physical_kept_probability_and_lost_fiber_sum
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (a b : PhysicalPoint d → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ψ : PhysicalConfig d n → ℂ) (X : PhysicalConfig d n) :
    ((n+1:ℕ):ℝ)*Complex.normSq (literalPhysicalKept δ ε a b ψ X)+
      ∑ j ∈ Finset.range (n+1), Complex.normSq (literalPhysicalLost δ ε a b ψ j X) =
      ((n+1:ℕ):ℝ)*(minimumKeep ε (a (X 0)) (b (X 0)))^2*Complex.normSq (ψ X) := by
  let θ := minimumKeep ε (a (X 0)) (b (X 0))
  let g (k : ℕ) (_ : PhysicalPoint d × (Fin n → PhysicalPoint d)) :=
    literalKeepGateList δ ε a b k X
  let e (k : ℕ) (_ : PhysicalPoint d × (Fin n → PhysicalPoint d)) :=
    literalLostGateList δ ε a b k X
  let z : PhysicalPoint d × (Fin n → PhysicalPoint d) := 0
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hGate := exact_squared_gate_telescope g e
    (fun j _ => literal_gate_lists_exact_sq_partition δ hε hε₁ a b ha hb j X) (n+1) z
  have hKept : Complex.normSq (literalPhysicalKept δ ε a b ψ X) =
      θ^2*(gatePrefix g (n+1) z)^2*Complex.normSq (ψ X) := by
    unfold literalPhysicalKept
    rw [Complex.normSq_mul,Complex.normSq_ofReal,← literal_kept_gate_as_physical_product]
    simp only [← pow_two,mul_pow,g,gatePrefix,θ]
  have hLost (j : ℕ) : Complex.normSq (literalPhysicalLost δ ε a b ψ j X) =
      (N*θ^2*Complex.normSq (ψ X))*(gatePrefix g j z*e j z)^2 := by
    unfold literalPhysicalLost
    rw [Complex.normSq_mul,Complex.normSq_ofReal]
    simp only [← pow_two,mul_pow,Real.sq_sqrt hN,gatePrefix,g,e,θ,N]
    ring
  change N*Complex.normSq (literalPhysicalKept δ ε a b ψ X)+_ = N*θ^2*Complex.normSq (ψ X)
  rw [hKept]
  simp_rw [hLost,← Finset.mul_sum]
  calc
    _ = (N*θ^2*Complex.normSq (ψ X))*
        ((gatePrefix g (n+1) z)^2+∑ j ∈ Finset.range (n+1), (gatePrefix g j z*e j z)^2) := by ring
    _ = _ := by rw [hGate,mul_one]

end FermionicRecovery
