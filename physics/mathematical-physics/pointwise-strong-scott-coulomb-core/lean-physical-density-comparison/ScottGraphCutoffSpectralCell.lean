import ScottActualRadianGraph

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap FourierTransform
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H:=InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1000000

/-- The exact L² cutoff graph and its two energy bounds imply the
local spectral density cell for the canonical continuous uncut tag.
This bypasses any independent L¹ graph witness. -/
theorem actual_cutoff_graph_spectral_cell (u:(B).domain)(U:L)(hu:(u:L)=U)
    (b:Space 3→ℝ)(T:Space 3→H)(seq:ℕ→Space 3→H)
    (hone:∀ x∈ball (0:Space 3) 1,b x=1)
    (hG:TagGraphApprox (fun x=>b x • U x) T seq){K M:ℝ}
    (hMass:(∫ x:Space 3,‖b x • U x‖^2)≤K*M)
    (hEnergy:(∫ x:Space 3,‖T x‖^2)≤K*M):
    SpectralDensityCell (E:=H) (fun x=>‖actualTagContinuousRep u x‖^2) K M:=by
  obtain ⟨v,hv,hTv⟩:=tag_graph_approx_actual_domain _ _ _ hG
  have hMass':‖(v:L)‖^2≤K*M:=by
    rw [hv,l2_norm_sq_physical]; exact hMass
  have hEnergy':‖B v‖^2≤K*M:=by
    rw [hTv,l2_norm_sq_physical]; exact hEnergy
  have hV:=actual_tag_continuous_rep v
  have hU:=actual_tag_continuous_rep u
  have hU':U=ᵐ[volume] actualTagContinuousRep u:=by rw [←hu];exact hU.2
  have hV':(fun x=>b x • U x)=ᵐ[volume] actualTagContinuousRep v:=by
    have h:=hV.2
    rw [hv] at h
    exact hG.hU.coeFn_toLp.symm.trans h
  have hEq:actualTagContinuousRep v=ᵐ[volume.restrict (ball (0:Space 3) 1)] actualTagContinuousRep u:=by
    change ∀ᵐ x ∂(volume.restrict (ball (0:Space 3) 1)),actualTagContinuousRep v x=actualTagContinuousRep u x
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hU',hV'] with x hx hv hball
    rw [hone x hball,one_smul] at hv
    exact hv.symm.trans hx
  have hRep:=Measure.eqOn_open_of_ae_eq hEq isOpen_ball hV.1.continuousOn hU.1.continuousOn
  obtain ⟨hA,hLA,hm,hn,hR⟩:=actual_radian_graph_spectral v
  have hScale:(radianScale^3)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ radianScale_ge_one)
  refine ⟨radianAmplitude (actualFourierUnitary (v:L)),hA,hLA,?_,?_,?_⟩
  · rw [hm]
    exact (mul_le_of_le_one_left (sq_nonneg _) hScale).trans hMass'
  · rw [hn]
    exact (mul_le_of_le_one_left (sq_nonneg _) hScale).trans hEnergy'
  · intro x hx
    rw [hR, hRep hx]

end
end ScottKinetic
#print axioms ScottKinetic.actual_cutoff_graph_spectral_cell
