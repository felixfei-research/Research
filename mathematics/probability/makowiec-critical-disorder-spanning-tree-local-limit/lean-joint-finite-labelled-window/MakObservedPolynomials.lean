import MakCostCoupling
import MakEdgePolynomial
open Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer (vertexDelta edge_basis_pairing)
variable {V : Type*} [DecidableEq V]

noncomputable def orientedBond (u v : V) (c : ℝ) : L2 V :=
  Real.sqrt c • (vertexDelta u - vertexDelta v)

theorem orientedBond_norm (u v : V) (c : ℝ) (hc : c≤1) :
    ‖orientedBond u v c‖ ≤ 2 := by
  unfold orientedBond
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hSub := norm_sub_le (vertexDelta u) (vertexDelta v)
  rw [delta_norm,delta_norm,one_add_one_eq_two] at hSub
  have hc' := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_one] at hc'
  exact (mul_le_mul_of_nonneg_left hSub (Real.sqrt_nonneg c)).trans
    (by simpa using mul_le_mul_of_nonneg_right hc' (by norm_num : (0:ℝ)≤2))

theorem orientedBondPair (u v : V) (c : ℝ) (g : L2 V) :
    ⟪orientedBond u v c,g⟫_ℝ = Real.sqrt c * (g u-g v) := by
  simp [orientedBond,real_inner_smul_left,inner_sub_left,edge_basis_pairing]

theorem orientedBond_eval_tendsto (u v : V) (c : ℕ→ℝ) (c₀ : ℝ)
    (h : Tendsto c atTop (𝓝 c₀)) (i : V) :
    Tendsto (fun n => orientedBond u v (c n) i) atTop (𝓝 (orientedBond u v c₀ i)) := by
  change Tendsto (fun n => Real.sqrt (c n) * ((vertexDelta u-vertexDelta v) i)) atTop
    (𝓝 (Real.sqrt c₀*((vertexDelta u-vertexDelta v) i)))
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp h).mul_const _

/-- At a common retained shape on the actual locally coupled graphs, joint
regularized transfer entries are determined by convergent edge labels in
finite enlarged unmarked windows. `C` lists potential one-step destinations,
including the diagonal. `hb` allows the standard finite cutoff degree bound. -/
theorem actual_bond_resolvent_convergence [Nontrivial (L2 V)]
    (N : ℕ → BoundedConductances V) (N₀ : BoundedConductances V)
    (D : ℝ) (hD : ∀ n, (N n).D=D) (hD₀ : N₀.D=D)
    (G : SimpleGraph V) (C : V→Finset V)
    (hAdj : ∀ i j, j∈C i → i=j ∨ G.Adj i j)
    (hRow₀ : ∀ i, insert i (N₀.nbr i) ⊆ C i)
    (hRow : ∀ i, ∀ᶠ n in atTop, insert i ((N n).nbr i) ⊆ C i)
    (hCoeff : ∀ i j, j∈C i →
      Tendsto (fun n => (N n).c i j) atTop (𝓝 (N₀.c i j)))
    {ε : ℝ} (hε : 0<ε) (a₁ a₂ b₁ b₂ : V)
    (c d : ℕ→ℝ) (c₀ d₀ : ℝ) (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hcb : ∀ n,c n≤1) (hdb : ∀ n,d n≤1) (hcb₀ : c₀≤1) (hdb₀ : d₀≤1) :
    Tendsto (fun n => ⟪orientedBond a₁ a₂ (c n),
      (N n).resolvent hε (orientedBond b₁ b₂ (d n))⟫_ℝ)
      atTop (𝓝 ⟪orientedBond a₁ a₂ c₀, N₀.resolvent hε (orientedBond b₁ b₂ d₀)⟫_ℝ) := by
  apply bounded_bilinear_resolvent_tendsto N N₀ D hD hD₀ hε
    (fun n => orientedBond a₁ a₂ (c n)) (fun n => orientedBond b₁ b₂ (d n))
    (orientedBond a₁ a₂ c₀) (orientedBond b₁ b₂ d₀) 4 (by norm_num)
  · intro n
    calc
      _ ≤ 2*2 := mul_le_mul (orientedBond_norm _ _ _ (hcb n)) (orientedBond_norm _ _ _ (hdb n))
        (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  · calc
      _ ≤ 2*2 := mul_le_mul (orientedBond_norm _ _ _ hcb₀) (orientedBond_norm _ _ _ hdb₀)
        (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  · intro k
    have hpoint (i : V) :
        Tendsto (fun n => ((((N n).step hε).operator)^k) (orientedBond b₁ b₂ (d n)) i)
          atTop (nhds ((((N₀.step hε).operator)^k) (orientedBond b₁ b₂ d₀) i)) := by
      apply local_sparse_power_tendsto G (fun n => (N n).step hε) (N₀.step hε) C
        (fun n => orientedBond b₁ b₂ (d n)) (orientedBond b₁ b₂ d₀) k i
      · intro u _
        exact ⟨hRow₀ u,hRow u⟩
      · exact hAdj
      · intro u _ v hv
        exact physical_step_coeff_tendsto N N₀ D hD hD₀ hε u v (C u)
          ((subset_insert _ _).trans (hRow₀ u))
          ((hRow u).mono fun n h => (subset_insert _ _).trans h)
          (hCoeff u v hv) (hCoeff u)
      · exact orientedBond_eval_tendsto b₁ b₂ d d₀ hd
    simp only [orientedBondPair]
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hc).mul ((hpoint a₁).sub (hpoint a₂))

end MakWindow
