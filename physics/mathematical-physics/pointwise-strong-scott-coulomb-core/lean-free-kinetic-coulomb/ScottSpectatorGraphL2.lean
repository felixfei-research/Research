import ScottSpectatorYosida

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology LinearPMap FourierTransform
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectatorStep (n:ℕ):ℝ := ((n:ℝ)+1)⁻¹
lemma spectator_step_pos (n:ℕ):0<spectatorStep n:=by unfold spectatorStep;positivity
lemma spectator_step_zero : Tendsto spectatorStep atTop (𝓝 0):=by
  have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) (fun n=>by linarith) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

set_option maxHeartbeats 1000000 in
/-- The required bounded-positive graph approximations follow from actual
nonnegative self-adjointness, without invoking a spectral PVM. -/
theorem positive_selfadjoint_tag_graph_truncations (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (G AG:Space→H)(hG:MemLp G 2 volume)(hAG:MemLp AG 2 volume)
    (hGraph:∀ᵐ x ∂volume,(G x,AG x)∈A.graph):
    ∃ B:ℕ→H→L[ℂ] H,
      (∀ n z,0≤(⟪z,B n z⟫_ℂ).re) ∧
      Tendsto (fun n=>∫ x:Space,‖B n (G x)-AG x‖^2) atTop (𝓝 0):=by
  let B:=fun n=>spectatorYosida A hA hpos (spectatorStep n) (spectator_step_pos n)
  refine ⟨B,fun n z=>spectator_yosida_positive A hA hpos (spectator_step_pos n) z,?_⟩
  let J:=fun n=>spectatorResolvent A hA hpos (spectatorStep n) (spectator_step_pos n)
  have hEq:∀ n,∀ᵐ x ∂volume, B n (G x)=J n (AG x):=by
    intro n
    filter_upwards [hGraph] with x hx
    obtain ⟨u,hu⟩:=A.mem_graph_iff.mp hx
    change (u:H)=G x ∧ A u=AG x at hu
    rw [←hu.1,←hu.2]
    exact spectator_yosida_graph A hA hpos (spectator_step_pos n) u
  have hI:Integrable (fun x:Space=>4*‖AG x‖^2):=
    ((memLp_two_iff_integrable_sq_norm hAG.1).mp hAG).const_mul 4
  have hMeas:∀ n,AEStronglyMeasurable (fun x:Space=>‖J n (AG x)-AG x‖^2) volume:=by
    intro n
    exact ((( (J n).continuous.comp_aestronglyMeasurable hAG.1).sub hAG.1).norm).pow 2
  have hBound:∀ n,∀ᵐ x ∂volume, ‖‖J n (AG x)-AG x‖^2‖≤4*‖AG x‖^2:=by
    intro n;filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h:= (norm_sub_le (J n (AG x)) (AG x)).trans
      (add_le_add_right (spectator_resolvent_contract A hA hpos (spectator_step_pos n) _) _)
    nlinarith only [h,norm_nonneg (J n (AG x)-AG x),norm_nonneg (AG x)]
  have hLim:∀ᵐ x ∂volume,Tendsto (fun n=>‖J n (AG x)-AG x‖^2) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [] with x
    have hh:=spectator_resolvent_strong A hA hpos spectatorStep spectator_step_pos spectator_step_zero (AG x)
    simpa using ((hh.sub (tendsto_const_nhds (x:=AG x))).norm.pow 2)
  have hD:=tendsto_integral_of_dominated_convergence (fun x:Space=>4*‖AG x‖^2)
    hMeas hI hBound hLim
  simp only [integral_zero] at hD
  apply hD.congr
  intro n
  apply integral_congr_ae
  filter_upwards [hEq n] with x hx
  rw [hx]

theorem actual_selfadjoint_spectator_pair (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (G T AG:Space→H)
    (hG:Integrable G)(hGL:MemLp G 2 volume)(hT:Integrable T)(hTL:MemLp T 2 volume)
    (hAG:MemLp AG 2 volume)
    (hMult:∀ k,𝓕 T k=lapMultiplier k • 𝓕 G k)
    (hGraph:∀ᵐ x ∂volume,(G x,AG x)∈A.graph):
    0≤(∫ x:Space,⟪T x,AG x⟫_ℂ).re:=by
  obtain ⟨B,hB,hApprox⟩:=positive_selfadjoint_tag_graph_truncations A hA hpos G AG hGL hAG hGraph
  exact positive_spectator_pair_graph G T AG B hB hG hGL hT hTL hAG hMult hApprox

end
end ScottFourier
#print axioms ScottFourier.positive_selfadjoint_tag_graph_truncations
#print axioms ScottFourier.actual_selfadjoint_spectator_pair
