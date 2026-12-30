import ASEP1DLabMovingDualMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labWeightedBlockCentered_apply (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (a b i j:ℤ→ℤ) (w:ℤ→ℝ) (η:ℤ→Bool):
    (labWeightedBlockCentered ρ hρ hρ1 V a b i j w).1 η=∑x∈V,w x*(labBlockCenteredCylinder ρ hρ hρ1 (Finset.Icc (a x) (b x)) (i x) (j x)).1 η:=by
  unfold labWeightedBlockCentered
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
theorem labGeneratingMovingBlock_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(V U:Finset ℤ) (a b i j:ℤ→ℤ) (w:NNReal→ℤ→ℝ)
    (hi:∀x∈V,i x∈Finset.Icc (a x) (b x)) (hj:∀x∈V,j x∈Finset.Icc (a x) (b x))
    (hij:∀x∈V,i x≠j x) (hV:∀x∈V,2≤(Finset.Icc (a x) (b x)).card)
    (hW:∀x∈V,Finset.Ico (a x) (b x)⊆U) (L M:ℕ)
    (hL:∀x∈V,(Finset.Ico (a x) (b x)).card≤L)
    (hM:∀z∈U,(V.filter (fun x=>z∈Finset.Ico (a x) (b x))).card≤M)
    (Q:ℤ→ℝ) (hQ:∀x,0≤Q x) (hwLip:∀x∈V,∀s t:NNReal,|w s x-w t x|≤Q x*|(s:ℝ)-(t:ℝ)|)
    (hwM:∀x∈V,Measurable (fun v:ℝ=>w v.toNNReal x)) (B:ℝ) (hB:0≤B) (hwB:∀t,∑x∈V,(w t x)^2≤B)
    (T:NNReal) (ε:ℝ) (hε:0<ε),
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|∃t:NNReal,t≤T∧ε < |∫v in (0:ℝ)..(t:ℝ),(labWeightedBlockCentered ρ hρ hρ1 V a b i j (w v.toNNReal)).1 (actualLabOccupation S ω v.toNNReal)|}≤
      ENNReal.ofReal (C*(T:ℝ)*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*B/ε^2):=by
  obtain ⟨C,hC,hDual⟩:=labGeneratingBlockActualDual ρ hρ hρ1 S hS p hp hgen
  refine ⟨768*C,by positivity,?_⟩
  intro V U a b i j w hi hj hij hV hW L M hL hM Q hQ hwLip hwM B hB hwB T ε hε
  let A:=C*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*B
  have hA:0≤A:=by unfold A;positivity
  let F:=fun t=>labWeightedBlockCentered ρ hρ hρ1 V a b i j (w t)
  let P:=fun x=>labBlockCenteredCylinder ρ hρ hρ1 (Finset.Icc (a x) (b x)) (i x) (j x)
  have hFM:Measurable (fun q:ℝ×(ℤ→Bool)=>(F q.1.toNNReal).1 q.2):=by
    simp_rw [show ∀(t:NNReal) η,(F t).1 η=∑x∈V,w t x*(P x).1 η from fun t η=>labWeightedBlockCentered_apply ρ hρ hρ1 V a b i j (w t) η]
    apply Finset.measurable_sum
    intro x hx
    exact ((hwM x hx).comp measurable_fst).mul ((P x).2.1.comp measurable_snd)
  have hBound:∀x,∃J:ℝ,∀η,|(P x).1 η|≤J:=fun x=>(P x).2.2.1
  choose J hJ using hBound
  have hJ0(x:ℤ):0≤J x:=(abs_nonneg _).trans (hJ x default)
  let H:=∑x∈V,Q x*J x
  have hH:0≤H:=Finset.sum_nonneg fun x _=>mul_nonneg (hQ x) (hJ0 x)
  have hLip:∀s t:NNReal,∀η,|(F s).1 η-(F t).1 η|≤H*|(s:ℝ)-(t:ℝ)|:=by
    intro s t η
    have he(u:NNReal):(F u).1 η=∑x∈V,w u x*(P x).1 η:=labWeightedBlockCentered_apply ρ hρ hρ1 V a b i j (w u) η
    rw [he,he,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold H
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    rw [←sub_mul,abs_mul]
    calc
      _≤(Q x*|(s:ℝ)-(t:ℝ)|)*J x:=mul_le_mul (hwLip x hx s t) (hJ x η) (abs_nonneg _) (mul_nonneg (hQ x) (abs_nonneg _))
      _=_:=by ring
  have hF:∀t (G:LineCylinderSpace),(inner ℝ (lineCylinderToLp ρ hρ hρ1 (F t)) (lineCylinderToLp ρ hρ hρ1 G))^2≤(Real.sqrt A)^2*labCylinderEnergy S p K ρ hρ hρ1 G:=by
    intro t G
    let R:=physicalCylinderRadius G
    have hR:0≤R:=(physicalCylinderRadius_spec G).1
    have hSup:labPhysicalSupport R G.1:=orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec G).2
    obtain ⟨hGM,⟨D,hD⟩,_⟩:=G.2
    have H:=hDual G V U a b i j (w t) hi hj hij hV hW L M hL hM R K hR (by omega) hZ hSup
    rw [Real.sq_sqrt hA]
    unfold labCylinderEnergy
    rw [←labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R K hR (by omega) hZ G.1 hSup hGM D hD] at H
    change _≤A*(∫η,labArrowSquare S p R K G.1 η∂palmMeasure ρ hρ hρ1)
    apply H.trans
    unfold A
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwB t) (by positivity))
    exact labCylinderEnergy_nonneg S p hp K ρ hρ hρ1 G
  have H:=labMovingDual_physicalMaximal S hS hSym ρ hρ hρ1 p hp hpos K hK hZ F hFM H hH hLip (Real.sqrt A) (Real.sqrt_nonneg _) hF T ε hε
  rw [Real.sq_sqrt hA] at H
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  unfold A
  ring_nf
  exact le_rfl
#print axioms labWeightedBlockCentered_apply
#print axioms labGeneratingMovingBlock_physicalMaximal
end
end ASEP1D
