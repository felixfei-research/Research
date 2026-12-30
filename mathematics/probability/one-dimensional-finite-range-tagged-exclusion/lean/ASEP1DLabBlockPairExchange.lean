import ASEP1DLabBlockPairPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labCenteredOcc_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (η:ℤ→Bool) (x:ℤ):
    |labCenteredOcc ρ η x|≤1:=by
  unfold labCenteredOcc labOccReal
  split_ifs<;>rw [abs_le]<;>constructor<;>linarith

theorem labBlockPairExchange (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (i j x y:ℤ)
    (hi:i∈V) (hj:j∈V) (hx:x∈V) (hy:y∈V) (hij:i≠j) (hxy:x≠y)
    (G:ℝ→ℝ) (hG:Measurable G):
    (∫η,G (labBlockCountReal V η)*labCenteredOcc ρ η i*labCenteredOcc ρ η j ∂palmMeasure ρ hρ hρ1)=
      ∫η,G (labBlockCountReal V η)*labCenteredOcc ρ η x*labCenteredOcc ρ η y ∂palmMeasure ρ hρ hρ1:=by
  obtain ⟨e,hei,hej,he⟩:=labBlockPairPermutation V i j x y hi hj hx hy hij hxy
  let H:=fun η:ℤ→Bool=>G (labBlockCountReal V η)*labCenteredOcc ρ η i*labCenteredOcc ρ η j
  have hH:Measurable H:=((hG.comp (labBlockCount_measurable V)).mul (labCenteredOcc_measurable ρ i)).mul (labCenteredOcc_measurable ρ j)
  have HH:(∫η,H (η∘e) ∂palmMeasure ρ hρ hρ1)=∫η,H η ∂palmMeasure ρ hρ hρ1:=by
    rw [←integral_map (linePermutation_measurable e).aemeasurable hH.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
  change _=_
  unfold H at HH
  simp_rw [labBlockCount_perm V e he,labCenteredOcc_perm,hei,hej] at HH
  exact HH.symm

theorem labBlockPairWeighted_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (i j:ℤ)
    (G:ℝ→ℝ) (hG:Measurable G) (K:ℝ) (hK:0≤K) (hGB:∀u,|G u|≤K):
    Integrable (fun η=>G (labBlockCountReal V η)*labCenteredOcc ρ η i*labCenteredOcc ρ η j) (palmMeasure ρ hρ hρ1):=by
  have H:Measurable (fun η=>G (labBlockCountReal V η)*labCenteredOcc ρ η i*labCenteredOcc ρ η j):=
    ((hG.comp (labBlockCount_measurable V)).mul (labCenteredOcc_measurable ρ i)).mul (labCenteredOcc_measurable ρ j)
  apply Integrable.of_bound H.stronglyMeasurable.aestronglyMeasurable K
  apply Eventually.of_forall;intro η
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  calc
    _ ≤ (K*1)*1:=mul_le_mul (mul_le_mul (hGB _) (labCenteredOcc_bound ρ hρ hρ1 η i) (abs_nonneg _) hK) (labCenteredOcc_bound ρ hρ hρ1 η j) (abs_nonneg _) (by positivity)
    _ = K:=by ring
#print axioms labCenteredOcc_bound
#print axioms labBlockPairExchange
#print axioms labBlockPairWeighted_integrable
end
end ASEP1D
