import ScottLpFunctionalExtraction

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

/-- The precise generic compactness premise previously external to the
physical TF direct method, now derived from actual Hölder pairings,
countable dense tests, scalar-product compactness, and the proved
variational representation of bounded functionals by a real L5/3 density. -/
theorem sc_generic_Lp_weak_subsequence_actual : GenericLpWeakSubsequence:=by
  intro u K huM huLp hNorm
  let F:ℕ→ScottDualFunctional:=fun n=>scPairingFunctional (u n) (huLp n)
  have hK:0≤K:=(sc_primal_norm_nonnegative (u 0)).trans (hNorm 0)
  have hF:∀ n,‖F n‖≤K:=fun n=>(sc_pairing_functional_norm (u n) (huLp n)).trans (hNorm n)
  obtain ⟨φ,G,hφ,hG⟩:=sc_dual_functional_subseq F K hK hF
  obtain ⟨f,hfm,hflp,hrep⟩:=sc_dual_functional_actual_density G
  refine ⟨φ,f,hφ,hfm,hflp,?_⟩
  intro ψ hψ
  let v:ScottDualLp:=hψ.toLp ψ
  have hv:(v:X→ℝ)=ᵐ[volume]ψ:=hψ.coeFn_toLp
  have HF:∀ n,F (φ n) v=∫ x:X,u (φ n) x*ψ x:=by
    intro n
    rw [show F (φ n) v=∫ x:X,u (φ n) x*v x from sc_pairing_functional_apply _ _ _]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  have HG:G v=∫ x:X,f x*ψ x:=by
    rw [hrep v]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  have H:=hG v
  simp_rw [HF,HG] at H
  exact H

end
end ScottKinetic
#print axioms ScottKinetic.sc_generic_Lp_weak_subsequence_actual
