import LiebActualFermionicPoincare

/-! Fermionic simultaneous position-spin exchange gives oddness in the
all-one spin channel. Consequently the scaled tube-mass premise in
the earlier sewn strong endpoint follows from actual Sobolev graph
convergence and the proven relative Poincare estimate. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "I" => (Fin (n+2)×Fin (d+1))
local notation "J" => Fin (d+1)
local notation "V" => ActualSpinFibre (n+1) s K
local notation "P" => (actualSpinAllOneProjection : V→L[ℝ] V)

theorem actual_projected_first_exchange_odd (v : X→V)
    (h : ∀ᵐ x : X ∂volume,∀ a : ActualSpinString (n+1) s,
      (v (actualFirstParticleExchange x)) (fun j=>a (Equiv.swap (0:Fin (n+2)) 1 j))= -v x a) :
    ∀ᵐ x : X ∂volume,P (v (actualFirstParticleExchange x))= -P (v x) := by
  filter_upwards [h] with x hx
  apply PiLp.ext
  intro a
  rw [actual_spin_projection_apply]
  change (if a=actualAllOneSpin (n+1) s then v (actualFirstParticleExchange x) a else 0)= -P (v x) a
  rw [actual_spin_projection_apply]
  by_cases ha : a=actualAllOneSpin (n+1) s
  · subst a
    simp only [if_pos rfl]
    exact hx (actualAllOneSpin (n+1) s)
  · simp [ha]

theorem actual_projected_physical_fermionic_poincare (Ω : Set X) (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph Ω v w)
    (hOdd : ∀ᵐ x : X ∂volume,∀ a : ActualSpinString (n+1) s,
      (v (actualFirstParticleExchange x)) (fun j=>a (Equiv.swap (0:Fin (n+2)) 1 j))= -v x a)
    (ell : ℝ) (hℓ : 0<ell) :
    actualPhysicalTubeCost ell (fun x=>P (v x))≤
      16*ell^2*((2:ℝ)^(d+1)-1)*∑ j : J,
        (actualPhysicalTubeCost ell (fun x=>P (w (0,j) x))+actualPhysicalTubeCost ell (fun x=>P (w (1,j) x))) := by
  obtain ⟨F,rfl,rfl,hS,hA,hD⟩ := h
  have hodd := actual_projected_first_exchange_odd F.value hOdd
  have hP := actual_fermionic_relative_tube_poincare (F.mapCLM P) ell hℓ hodd
  exact hP

theorem actual_projected_fermionic_scaled_tube_vanishes (Ω : Set X) (hΩ : IsOpen Ω)
    (v : ℕ→X→V) (w : ℕ→I→X→V) (w0 : I→X→V) (v0 : X→V)
    (h : ∀ k,ActualConfigSmoothDirichletGraph Ω (v k) (w k))
    (h0 : ActualConfigSmoothDirichletGraph Ω v0 w0)
    (hOdd : ∀ k,∀ᵐ x : X ∂volume,∀ a : ActualSpinString (n+1) s,
      (v k (actualFirstParticleExchange x)) (fun j=>a (Equiv.swap (0:Fin (n+2)) 1 j))= -v k x a)
    (ell : ℕ→ℝ) (hℓ : ∀ k,0<ell k) (hL : Tendsto ell atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun k=>∫ x,‖w k i x-w0 i x‖^2) atTop (𝓝 0)) :
    Tendsto (fun k=>actualPhysicalTubeCost (ell k) (fun x=>P (v k x))/(ell k)^2) atTop (𝓝 0) := by
  have hm k := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr (h k))
  have hm0 := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr h0)
  let D i k := actualPhysicalTubeCost (ell k) (fun x=>P (w k i x))
  have hD (i : I) : Tendsto (D i) atTop (𝓝 0) :=
    actual_projected_physical_tube_cost_zero (Nat.zero_lt_succ n) ell hL (fun k=>w k i) (w0 i)
      (fun k=>(hm k).2 i) (hm0.2 i) (hSd i)
  let T k := ∑ j : J,(D (0,j) k+D (1,j) k)
  have hT : Tendsto T atTop (𝓝 0) := by
    have ht := tendsto_finset_sum (Finset.univ : Finset J) (fun j _=>(hD (0,j)).add (hD (1,j)))
    simpa only [T,add_zero,Finset.sum_const_zero] using ht
  let C := 16*((2:ℝ)^(d+1)-1)
  have hCt : Tendsto (fun k=>C*T k) atTop (𝓝 0) := by simpa using hT.const_mul C
  apply squeeze_zero (fun k=>div_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)) _ hCt
  intro k
  apply (div_le_iff₀ (sq_pos_of_pos (hℓ k))).mpr
  have hb := actual_projected_physical_fermionic_poincare Ω (v k) (w k) (h k) (hOdd k) (ell k) (hℓ k)
  refine hb.trans_eq ?_
  change 16*(ell k)^2*((2:ℝ)^(d+1)-1)*T k=C*T k*(ell k)^2
  unfold C
  ring
#print axioms actual_projected_first_exchange_odd
#print axioms actual_projected_physical_fermionic_poincare
#print axioms actual_projected_fermionic_scaled_tube_vanishes
end LiebFiniteSpinSewing
