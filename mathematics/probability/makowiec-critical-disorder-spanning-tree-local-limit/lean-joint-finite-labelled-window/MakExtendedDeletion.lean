import MakGraphDeletion
import MakResolventEnergy
import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped NNReal ENNReal InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem sq_l2_lift {I : Type*} (g : I → ℝ)
    (hg : (∑' i, ENNReal.ofReal ((g i)^2)) ≠ ∞) :
    ∃ q : L2 I, (∀ i, q i = g i) ∧ ENNReal.ofReal (‖q‖^2) = ∑' i, ENNReal.ofReal ((g i)^2) := by
  let h : I → ℝ≥0 := fun i => ⟨(g i)^2, sq_nonneg _⟩
  have h' (i) : (h i : ℝ≥0∞) = ENNReal.ofReal ((g i)^2) := by
    exact (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg (g i))).symm
  have hs : Summable (fun i => (h i : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa only [h'] using hg)
  let q : L2 I := ⟨g, ℓ2_mk_sq g hs⟩
  refine ⟨q,fun _ => rfl,?_⟩
  rw [ℓ2_norm_sq]
  change ENNReal.ofReal (∑' i, (h i : ℝ)) = _
  rw [← NNReal.coe_tsum, ENNReal.ofReal_coe_nnreal, ENNReal.coe_tsum (NNReal.summable_coe.mp hs)]
  simp_rw [h']

theorem physical_extended_deletion (N : Network V E) (M : Network V F)
    {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    ENNReal.ofReal (⟪x,vertexResolvent N ε x⟫_ℝ -
      ⟪x,vertexResolvent (unionNetwork N M) ε x⟫_ℝ)
      ≤ ∑' e, ENNReal.ofReal ((edgeGrad M (vertexResolvent N ε x) e)^2) := by
  by_cases hd : (∑' e, ENNReal.ofReal ((edgeGrad M (vertexResolvent N ε x) e)^2)) = ∞
  · rw [hd]; exact le_top
  · obtain ⟨q,hq,he⟩ := sq_l2_lift (fun e => edgeGrad M (vertexResolvent N ε x) e) hd
    rw [← he]
    exact ENNReal.ofReal_le_ofReal ((physical_resolvent_deletion N M hε x).2 q hq)

theorem vertex_transport_reverse_sum (N : Network V E) (M : Network V F)
    {ε : ℝ} (hε : 0<ε) (e : F) :
    (∑' i, ENNReal.ofReal ((edgeGrad M (vertexResolvent N ε (vertexDelta i)) e)^2)) ≤
      ENNReal.ofReal (‖incidence M e‖^2/ε^2) := by
  simp_rw [deletion_vertex_reversal_pointwise N M hε]
  let u := vertexResolvent N ε (incidence M e)
  have hs := (ℓ2_summable_sq u).tsum_ofReal_ne_top
  obtain ⟨q,hq,he⟩ := sq_l2_lift (fun i => u i) hs
  have hqu : q = u := by ext i; exact hq i
  subst q
  rw [← he]
  apply ENNReal.ofReal_le_ofReal
  have hu := (resolvent_energy N hε (incidence M e)).1
  rw [← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hu _

theorem incidence_norm_squared_le (M : Network V F) (e : F) :
    ‖incidence M e‖^2 ≤ 2*M.conductance e := by
  have hδ (x : V) : ‖vertexDelta x‖ = 1 :=
    (lp.norm_single (E := fun _ : V => ℝ) (by norm_num : (0 : ENNReal)<2) x (1:ℝ)).trans (by norm_num)
  unfold incidence
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.positive e).le]
  by_cases he : M.head e = M.tail e
  · rw [he,sub_self, norm_zero]
    nlinarith [M.positive e]
  · have h : ⟪vertexDelta (M.head e),vertexDelta (M.tail e)⟫_ℝ=0 := by
      rw [edge_basis_pairing]
      simp [vertexDelta,lp.single_apply,he,Ne.symm he]
    rw [norm_sub_sq_real, hδ, hδ, h]
    ring_nf
    apply le_rfl

theorem vertex_reverse_conductance_bound (N : Network V E) (M : Network V F)
    {ε : ℝ} (hε : 0<ε) (e : F) :
    (∑' i, ENNReal.ofReal ((edgeGrad M (vertexResolvent N ε (vertexDelta i)) e)^2)) ≤
      ENNReal.ofReal (2*M.conductance e/ε^2) :=
  (vertex_transport_reverse_sum N M hε e).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (incidence_norm_squared_le M e) (sq_nonneg _)))

theorem edge_reverse_conductance_bound (N : Network V E) (M : Network V F)
    {ε : ℝ} (hε : 0<ε) (e : F) :
    (∑' i, ENNReal.ofReal ((edgeGrad M (vertexResolvent N ε (incidence N i)) e)^2)) ≤
      ENNReal.ofReal (2*M.conductance e/ε) := by
  simp_rw [deletion_edge_reversal_pointwise N M hε]
  let u := (vertexLifted N ε (incidence M e)).snd
  have hs := (ℓ2_summable_sq u).tsum_ofReal_ne_top
  obtain ⟨q,hq,he⟩ := sq_l2_lift (fun i => u i) hs
  have hqu : q = u := by ext i; exact hq i
  subst q
  rw [← he]
  apply ENNReal.ofReal_le_ofReal
  exact (resolvent_energy N hε (incidence M e)).2.trans
    (div_le_div_of_nonneg_right (incidence_norm_squared_le M e) hε.le)

end MakWindow
