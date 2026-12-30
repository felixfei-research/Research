import ASEP1DPhysicalCompressedSwapEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem finiteCylinder_physicalSupport (V:Finset ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderCylinderSupport V F):
    ∃R:ℤ,0≤R∧orderPhysicalSupport R F:=by
  let R:=∑v∈V,|unsqueeze v|
  refine ⟨R,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro η ξ h
  apply hF
  intro x hx
  have hR:|unsqueeze x|≤R:=Finset.single_le_sum (f:=fun v=>|unsqueeze v|) (fun _ _=>abs_nonneg _) hx
  have H:=h (unsqueeze x) hR
  simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using H
def lineCylinderPerm (F:LineCylinderSpace) (e:ℤ≃ℤ):LineCylinderSpace:=
  ⟨fun η=>F.1 (η∘e),by
    obtain ⟨hM,⟨C,hC⟩,R,hR,hF⟩:=F.2
    let V:=orderPhysicalWindow R
    refine ⟨hM.comp (linePermutation_measurable e),⟨C,fun η=>hC _⟩,?_⟩
    apply finiteCylinder_physicalSupport (V.map e.toEmbedding)
    intro η ξ h
    apply orderPhysicalSupport_cylinder R F.1 hF
    intro x hx
    exact h (e x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)⟩
theorem lineCylinderLp_normSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace):
    ‖lineCylinderToLp ρ hρ hρ1 F‖^2=∫η,(F.1 η)^2∂palmMeasure ρ hρ hρ1:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)] with η he
  change (lineCylinderToLp ρ hρ hρ1 F) η=F.1 η at he
  rw [he,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
theorem lineCylinderPerm_norm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (e:ℤ≃ℤ):
    ‖lineCylinderToLp ρ hρ hρ1 (lineCylinderPerm F e)‖=‖lineCylinderToLp ρ hρ hρ1 F‖:=by
  have hi:(∫η,((lineCylinderPerm F e).1 η)^2∂palmMeasure ρ hρ hρ1)=∫η,(F.1 η)^2∂palmMeasure ρ hρ hρ1:=by
    change (∫η,(F.1 (η∘e))^2∂palmMeasure ρ hρ hρ1)=_
    rw [←integral_map (linePermutation_measurable e).aemeasurable (F.2.1.pow_const 2).aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
  have h:= (lineCylinderLp_normSq ρ hρ hρ1 (lineCylinderPerm F e)).trans (hi.trans (lineCylinderLp_normSq ρ hρ hρ1 F).symm)
  nlinarith [norm_nonneg (lineCylinderToLp ρ hρ hρ1 (lineCylinderPerm F e)),norm_nonneg (lineCylinderToLp ρ hρ hρ1 F)]
theorem lineCylinderPerm_sub (F G:LineCylinderSpace) (e:ℤ≃ℤ):
    lineCylinderPerm (F-G) e=lineCylinderPerm F e-lineCylinderPerm G e:=by
  apply Subtype.ext;rfl
theorem lineCylinderPerm_mul (F:LineCylinderSpace) (e f:Equiv.Perm ℤ):
    lineCylinderPerm (lineCylinderPerm F f) e=lineCylinderPerm F (e*f):=by
  apply Subtype.ext;rfl
#print axioms finiteCylinder_physicalSupport
#print axioms lineCylinderPerm_norm
#print axioms lineCylinderPerm_sub
#print axioms lineCylinderPerm_mul
end
end ASEP1D
