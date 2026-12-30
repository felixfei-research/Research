import ASEP1DLabGeneratingPathEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labGeneratingBlockActualDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤):
    ∃C:ℝ,0<C∧∀(F:LineCylinderSpace)
    (V U:Finset ℤ) (a b i j:ℤ→ℤ) (w:ℤ→ℝ)
    (hi:∀x∈V,i x∈Finset.Icc (a x) (b x)) (hj:∀x∈V,j x∈Finset.Icc (a x) (b x))
    (hij:∀x∈V,i x≠j x) (hV:∀x∈V,2≤(Finset.Icc (a x) (b x)).card)
    (hW:∀x∈V,Finset.Ico (a x) (b x)⊆U) (L M:ℕ)
    (hL:∀x∈V,(Finset.Ico (a x) (b x)).card≤L)
    (hM:∀z∈U,(V.filter (fun x=>z∈Finset.Ico (a x) (b x))).card≤M)
    (R K:ℤ) (hR:0≤R) (hK:0≤K) (hZ:∀z∈S,|z|≤K) (hSupport:labPhysicalSupport R F.1),
    (inner ℝ (lineCylinderToLp ρ hρ hρ1 (labWeightedBlockCentered ρ hρ hρ1 V a b i j w))
      (lineCylinderToLp ρ hρ hρ1 F))^2≤
        C*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*(-2*(∫η,F.1 η*labEnvGenerator S p R K F.1 η ∂palmMeasure ρ hρ hρ1)):=by
  obtain ⟨l,δ,hδ,hl,hsteps⟩:=labGeneratingWord_uniformRate S p hgen
  have hn:0<l.length:=by
    by_contra! h
    have H:l=[]:=List.length_eq_zero_iff.mp (by omega)
    rw [H,List.sum_nil] at hl
    omega
  let C:=128*(l.length:ℝ)^2/δ
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro F V U a b i j w hi hj hij hV hW L M hL hM R K hR hK hZ hSupport
  let R':ℤ:=R+labWordRadius l+∑x∈U,|x|
  have hRad:=labWordRadius_nonneg l
  have hUR:0≤∑x∈U,|x|:=Finset.sum_nonneg fun x hx=>abs_nonneg _
  have hRR:R≤R':=by unfold R';omega
  have hR':0≤R':=hR.trans hRR
  have hU:∀x∈U,|x|+labWordRadius l≤R'+K:=by
    intro x hx
    have H:|x|≤∑z∈U,|z|:=Finset.single_le_sum (fun z hz=>abs_nonneg z) hx
    unfold R';omega
  let B:=16*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)
  have hB:0≤B:=by unfold B;positivity
  let X:ℝ:=(inner ℝ (lineCylinderToLp ρ hρ hρ1 (labWeightedBlockCentered ρ hρ hρ1 V a b i j w)) (lineCylinderToLp ρ hρ hρ1 F))^2
  let D:=∑z∈U,labAdjacentDistance ρ hρ hρ1 F z ^ 2
  let E:ℝ:=-2*(∫η,F.1 η*labEnvGenerator S p R K F.1 η ∂palmMeasure ρ hρ hρ1)
  have H:X≤B*D:=labWeightedBlockCentered_dualSq ρ hρ hρ1 F V U a b i j w hi hj hij hV hW L M hL hM
  have G:=labGeneratingNearestEnergy_sum ρ hρ hρ1 F S hS p hp δ hδ l hsteps hl R' K U hU
  obtain ⟨hFM,⟨J,hJ⟩,_⟩:=F.2
  rw [labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R' K hR' hK hZ F.1 (labPhysicalSupport_mono hRR hSupport) hFM J hJ,
      ←labEnvGenerator_radius_eq S p R R' K hR hRR hZ F.1 hSupport] at G
  change δ*D≤8*(l.length:ℝ)^2*E at G
  have T:δ*X≤B*(8*(l.length:ℝ)^2*E):=by
    apply (mul_le_mul_of_nonneg_left H hδ.le).trans
    rw [mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left G hB
  change X≤C*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*E
  have HX:X≤(B*(8*(l.length:ℝ)^2*E))/δ:=(le_div_iff₀ hδ).mpr (by simpa only [mul_comm X δ] using T)
  apply HX.trans
  apply le_of_eq
  unfold B C
  field_simp
  <;> ring
#print axioms labGeneratingBlockActualDual
end
end ASEP1D
