import GarrigueClosedGraphLimit

noncomputable section
open scoped InnerProductSpace Topology
open Filter Set
namespace GarrigueFull
variable {H V K:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem bounded_graph_probe_limit (J:V→L[ℂ] H) (hI:Function.Injective J)
    (u:ℕ→V) (w:V) (M:ℝ) (hM:0≤M) (hB:∀ n,‖u n‖≤M) (hw:‖w‖≤M)
    (hJ:Tendsto (fun n=>J (u n)) atTop (𝓝 (J w)))
    (L:V→L[ℂ] K) (B:ℝ) (hB0:0≤B) (hU:∀ n,‖L (u n)‖≤B) :
    ‖L w‖≤B := by
  have ht := bounded_graph_limit_weak J hI u w M hM hB hw hJ (L.adjoint (L w))
  simp only [ContinuousLinearMap.adjoint_inner_right] at ht
  have hx : ‖⟪L w,L w⟫_ℂ‖≤ B*‖L w‖ := by
    apply le_of_tendsto ht.norm
    exact Eventually.of_forall fun n=>(norm_inner_le_norm (𝕜:=ℂ) _ _).trans
      (mul_le_mul_of_nonneg_right (hU n) (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hx
  simp at hx
  by_cases hn:‖L w‖=0
  · rwa [hn]
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
  nlinarith only [hx,hp]

variable {ι:Type*} [Fintype ι]

def finiteProbeMap (L:ι→V→L[ℂ] K) : V→L[ℂ] PiLp 2 (fun _:ι=>K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:ι=>K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

theorem finiteProbeMap_norm_square (L:ι→V→L[ℂ] K) (x:V) :
    ‖finiteProbeMap L x‖^2=∑ i,‖L i x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem bounded_graph_energy_limit (J:V→L[ℂ] H) (hI:Function.Injective J)
    (u:ℕ→V) (w:V) (M:ℝ) (hM:0≤M) (hB:∀ n,‖u n‖≤M) (hw:‖w‖≤M)
    (hJ:Tendsto (fun n=>J (u n)) atTop (𝓝 (J w)))
    (L:ι→V→L[ℂ] K) (B:ℝ) (hB0:0≤B) (hU:∀ n,(∑ i,‖L i (u n)‖^2)≤B) :
    (∑ i,‖L i w‖^2)≤B := by
  have hf := bounded_graph_probe_limit J hI u w M hM hB hw hJ (finiteProbeMap L)
    (Real.sqrt B) (Real.sqrt_nonneg B) (fun n=>le_of_sq_le_sq
      (by rw [finiteProbeMap_norm_square,Real.sq_sqrt hB0]; exact hU n) (Real.sqrt_nonneg B))
  have hd := pow_le_pow_left₀ (norm_nonneg _) hf 2
  rwa [finiteProbeMap_norm_square,Real.sq_sqrt hB0] at hd

#print axioms bounded_graph_probe_limit
#print axioms finiteProbeMap_norm_square
#print axioms bounded_graph_energy_limit
end GarrigueFull
