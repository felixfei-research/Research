import LondonActualFermionWeakH1Basis
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

lemma london_complex_real_readout (ℓ:ℂ→L[ℝ] ℝ)(c:ℂ)(t:ℝ):ℓ (c*(t:ℂ))=ℓ c*t:=by
  have H:c*(t:ℂ)=t•c:=by rw [Complex.real_smul,mul_comm]
  rw [H,map_smul]
  exact mul_comm _ _

/-- Actual complex spin-position wave through a real linear
readout has its literal Cartesian slopes as square-integrable
weak derivatives. For the real and imaginary readouts this is
the genuine complex H¹ gate for the fermionic trial. -/
theorem actual_london_fermion_readout_weak_H1
    (b:I→E)(y:S→E)(F:(S→E)→ℝ)(hBL:londonBoundedLip F)
    (hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))
    (hD:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,∀j:I,DifferentiableAt ℝ
      (fun t:ℝ=>F (londonSiteLine x i (b j) t)) 0)
    (hL:∀i:S,∀j:I,MemLp (fun x:S→E=>londonSiteSlope F x i (b j)) 2 (Measure.pi (fun _:S=>μ)))
    (ζ:(S→Fin 2)→ℂ)(s:S→Fin 2)(ℓ:ℂ→L[ℝ] ℝ)
    (hcs:HasCompactSupport (fun x:S→E=>ℓ (londonFermionTrial y F ζ x s))):
    londonGroupWeakH1 μ b (fun x:S→E=>ℓ (londonFermionTrial y F ζ x s)) ∧
    (∀i:S,∀j:I,(fun x=>londonSiteSlope (fun x=>ℓ (londonFermionTrial y F ζ x s)) x i (b j))=ᶠ[ae (Measure.pi (fun _:S=>μ))]
      (fun x=>ℓ (londonFermionSlope y F ζ x s i (b j)))):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let Q:=fun π:Equiv.Perm S=>londonAssignedEquiv y π
  let W:=fun x:S→E=>ℓ (londonFermionTrial y F ζ x s)
  let C:=fun π:Equiv.Perm S=>ℓ (londonFermionSpinCoefficient ζ s π)
  have hP:∀π:Equiv.Perm S,MeasurePreserving (Q π) ν ν:=fun π=>london_assigned_preserving μ y π
  have hW:W=(fun x:S→E=>∑π:Equiv.Perm S,C π*F (Q π x)):=by
    funext x;unfold W C
    rw [london_fermion_trial_coeff_sum,_root_.map_sum]
    simp_rw [london_complex_real_readout,Q,london_assigned_equiv_apply]
  have hWl:MemLp W 2 ν:=by
    rw [hW]
    exact memLp_finset_sum Finset.univ (fun π _=>(hF.comp_measurePreserving (hP π)).const_mul (C π))
  have hWL:londonBoundedLip W:=by
    rw [hW]
    exact londonBoundedLip.finset_sum Finset.univ _ (fun π _=>(londonBoundedLip.const (C π)).mul (by simpa only [Q,london_assigned_equiv_apply] using hBL.assigned y π))
  obtain ⟨K,hK⟩:=hWL.lipschitz
  have hDA:∀ᵐx:S→E ∂ν,∀π:Equiv.Perm S,∀i:S,∀j:I,DifferentiableAt ℝ
      (fun t:ℝ=>F (londonSiteLine (londonAssignedCoordinates y π x) i (b j) t)) 0:=by
    rw [ae_all_iff];intro π
    simpa only [Q,london_assigned_equiv_apply] using (hP π).quasiMeasurePreserving.ae hD
  have hDiff:∀ᵐx:S→E ∂ν,∀i:S,∀j:I,HasDerivAt (fun t:ℝ=>W (londonSiteLine x i (b j) t))
      (ℓ (londonFermionSlope y F ζ x s i (b j))) 0:=by
    filter_upwards [hDA] with x hx
    intro i j
    have H:=(london_fermion_slope_coeff_sum y F ζ s x i (b j) (fun π=>hx π _ _)).1
    exact ℓ.hasFDerivAt.comp_hasDerivAt 0 H
  have hSlEq:∀i:S,∀j:I,(fun x=>londonSiteSlope W x i (b j))=ᶠ[ae ν]
      (fun x=>ℓ (londonFermionSlope y F ζ x s i (b j))):=by
    intro i j
    filter_upwards [hDiff] with x hx
    exact (hx i j).deriv
  have hSsum:∀i:S,∀j:I,(fun x=>londonSiteSlope W x i (b j))=ᶠ[ae ν]
      (fun x=>∑π:Equiv.Perm S,C π*londonSiteSlope F (Q π x) (π.symm i) (b j)):=by
    intro i j
    filter_upwards [hSlEq i j,hDA] with x hx ha
    have H:=(london_fermion_slope_coeff_sum y F ζ s x i (b j) (fun π=>ha π _ _)).2
    rw [hx,H,_root_.map_sum]
    simp_rw [london_complex_real_readout,C,Q,london_assigned_equiv_apply]
  refine ⟨⟨hWl,?_⟩,hSlEq⟩
  intro i j
  refine ⟨(memLp_congr_ae (hSsum i j)).2 (memLp_finset_sum Finset.univ (fun π _=>((hL (π.symm i) j).comp_measurePreserving (hP π)).const_mul (C π))),
    actual_london_weak_directional_of_compact ν (Pi.single i (b j)) W (fun x=>londonSiteSlope W x i (b j))
      hK.continuous hcs (london_compact_lipschitz_direction_inc _ _ ⟨K,hK⟩) ?_⟩
  filter_upwards [hDiff,hSlEq i j] with x hx he
  rw [he]
  simpa only [london_site_line_eq_add_single] using hx i j

/-- True complex H¹ of the actual spin-antisymmetric physical
wave, with real and imaginary parts having the literal physical
kinetic slopes as weak square-integrable derivatives. -/
theorem actual_london_fermion_complex_weak_H1
    (b:I→E)(y:S→E)(r:S→ℝ)(F:(S→E)→ℝ)(hBL:londonBoundedLip F)
    (hSupp:∀x i,r i≤‖x i‖→F x=0)
    (hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))
    (hD:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,∀j:I,DifferentiableAt ℝ
      (fun t:ℝ=>F (londonSiteLine x i (b j) t)) 0)
    (hL:∀i:S,∀j:I,MemLp (fun x:S→E=>londonSiteSlope F x i (b j)) 2 (Measure.pi (fun _:S=>μ)))
    (ζ:(S→Fin 2)→ℂ)(s:S→Fin 2):
    londonGroupWeakH1 μ b (fun x:S→E=>(londonFermionTrial y F ζ x s).re) ∧
    londonGroupWeakH1 μ b (fun x:S→E=>(londonFermionTrial y F ζ x s).im) ∧
    (∀i:S,∀j:I,(fun x=>londonSiteSlope (fun x=>(londonFermionTrial y F ζ x s).re) x i (b j))=ᶠ[ae (Measure.pi (fun _:S=>μ))]
      (fun x=>(londonFermionSlope y F ζ x s i (b j)).re)) ∧
    (∀i:S,∀j:I,(fun x=>londonSiteSlope (fun x=>(londonFermionTrial y F ζ x s).im) x i (b j))=ᶠ[ae (Measure.pi (fun _:S=>μ))]
      (fun x=>(londonFermionSlope y F ζ x s i (b j)).im)):=by
  obtain ⟨hC1,hC2⟩:=london_fermion_trial_compact_parts y r F hSupp ζ s
  have H1:=actual_london_fermion_readout_weak_H1 μ b y F hBL hF hD hL ζ s Complex.reCLM hC1
  have H2:=actual_london_fermion_readout_weak_H1 μ b y F hBL hF hD hL ζ s Complex.imCLM hC2
  exact ⟨H1.1,H2.1,H1.2,H2.2⟩

#print axioms actual_london_fermion_complex_weak_H1
end
end LondonLower
