import ASEP1DLabArrowAdjoint
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labArrowUpdate_farEndpoints (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (η:ℤ→Bool) (u z:ℤ)
    (hu:R < |u|) (hv:R < |u+z|):F (labArrowUpdate η u z)=F η:=by
  apply hF
  intro x hx
  unfold labArrowUpdate
  split_ifs
  · unfold ordinaryJump
    have h1:x≠u:=by intro he;subst x;omega
    have h2:x≠u+z:=by intro he;rw [he] at hx;omega
    simp [h1,h2]
  · rfl
theorem labAdjoint_directionShift (R L z:ℤ) (hz:|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (H:((ℤ→Bool)→ℝ)→ℝ)
    (hH:H 0=0) (G:(ℤ→Bool)→ℝ):
    (∑u∈Finset.Icc (-(R+L)) (R+L),H (fun η=>G η*(F (labArrowUpdate η (u+z) (-z))-F η)))=
    ∑u∈Finset.Icc (-(R+L)) (R+L),H (fun η=>G η*(F (labArrowUpdate η u (-z))-F η)):=by
  let A:=Finset.Icc (-(R+L)) (R+L)
  let f:=fun u=>H (fun η=>G η*(F (labArrowUpdate η u (-z))-F η))
  change ∑u∈A,f (u+z)=∑u∈A,f u
  have he:(∑u∈A,f (u+z))=∑v∈A.image (fun u=>u+z),f v:=by
    rw [Finset.sum_image];intro a ha b hb h;change a+z=b+z at h;omega
  rw [he]
  apply Finset.sum_eq_of_zero_symmDiff
  · intro v hv hn
    have hfar:R+L < |v|:=by by_contra! h;exact hn (Finset.mem_Icc.mpr (abs_le.mp h))
    have hzero:(fun η=>G η*(F (labArrowUpdate η v (-z))-F η))=0:=by
      funext η
      rw [labArrowUpdate_farPhysical R L F hF η v (-z) (by simpa using hz) hfar,sub_self,mul_zero];rfl
    unfold f;rw [hzero,hH]
  · intro v hv hn
    have hn':v-z∉A:=fun h=>hn (Finset.mem_image.mpr ⟨v-z,h,by ring⟩)
    have hfar:R+L < |v-z|:=by by_contra! h;exact hn' (Finset.mem_Icc.mpr (abs_le.mp h))
    have hL:0≤L:=(abs_nonneg z).trans hz
    have h1:R < |v|:=by
      have H:=abs_sub v z
      linarith
    have h2:R < |v+-z|:=by rw [←sub_eq_add_neg];omega
    have hzero:(fun η=>G η*(F (labArrowUpdate η v (-z))-F η))=0:=by
      funext η
      rw [labArrowUpdate_farEndpoints R F hF η v (-z) h1 h2,sub_self,mul_zero];rfl
    unfold f;rw [hzero,hH]
theorem labEnvGenerator_adjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S)
    (p:ℤ→ℝ) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F G:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hG:labPhysicalSupport R G)
    (hFM:Measurable F) (hGM:Measurable G) (C D:ℝ) (hFC:∀η,|F η|≤C) (hGD:∀η,|G η|≤D):
    (∫η,F η*labEnvGenerator S p R L G η∂palmMeasure ρ hρ hρ1)=
      ∫η,G η*labEnvGenerator S (reversedLineRate p) R L F η∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hFC default)
  have hD0:0≤D:=(abs_nonneg (G default)).trans (hGD default)
  have hI (u z:ℤ):Integrable (fun η=>F η*(G (labArrowUpdate η u z)-G η)) μ:=by
    apply Integrable.of_bound (hFM.mul ((hGM.comp (labArrowUpdate_measurable u z)).sub hGM)).stronglyMeasurable.aestronglyMeasurable (C*(2*D))
    apply Eventually.of_forall;intro η
    rw [Real.norm_eq_abs];change |F η*(G (labArrowUpdate η u z)-G η)|≤_
    rw [abs_mul]
    exact mul_le_mul (hFC _) ((abs_sub _ _).trans (by linarith [hGD (labArrowUpdate η u z),hGD η])) (abs_nonneg _) hC0
  have hJ (u z:ℤ):Integrable (fun η=>G η*(F (labArrowUpdate η u z)-F η)) μ:=by
    apply Integrable.of_bound (hGM.mul ((hFM.comp (labArrowUpdate_measurable u z)).sub hFM)).stronglyMeasurable.aestronglyMeasurable (D*(2*C))
    apply Eventually.of_forall;intro η
    rw [Real.norm_eq_abs];change |G η*(F (labArrowUpdate η u z)-F η)|≤_
    rw [abs_mul]
    exact mul_le_mul (hGD _) ((abs_sub _ _).trans (by linarith [hFC (labArrowUpdate η u z),hFC η])) (abs_nonneg _) hD0
  have he1:(fun η=>F η*labEnvGenerator S p R L G η)=(fun η=>∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),F η*(G (labArrowUpdate η u z)-G η)):=by
    funext η
    unfold labEnvGenerator
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [mul_left_comm,Finset.mul_sum]
  have he2:(fun η=>G η*labEnvGenerator S (reversedLineRate p) R L F η)=(fun η=>∑z∈S,reversedLineRate p z*∑u∈Finset.Icc (-(R+L)) (R+L),G η*(F (labArrowUpdate η u z)-F η)):=by
    funext η
    unfold labEnvGenerator
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [mul_left_comm,Finset.mul_sum]
  rw [he1,he2]
  rw [integral_finset_sum _ (fun z _=>(integrable_finset_sum _ (fun u _=>hI u z)).const_mul _),
      integral_finset_sum _ (fun z _=>(integrable_finset_sum _ (fun u _=>hJ u z)).const_mul _)]
  have hterm:∀z∈S,(∫η,p z*∑u∈Finset.Icc (-(R+L)) (R+L),F η*(G (labArrowUpdate η u z)-G η)∂μ)=
    p z*∑u∈Finset.Icc (-(R+L)) (R+L),∫η,G η*(F (labArrowUpdate η u (-z))-F η)∂μ:=by
    intro z hz
    rw [integral_const_mul,integral_finset_sum _ (fun u _=>hI u z)]
    congr 1
    rw [Finset.sum_congr rfl (fun u _=>labArrowWeightedAdjoint ρ hρ hρ1 u z (fun h=>hS (h ▸ hz)) F G hFM hGM C D hFC hGD),Finset.sum_add_distrib]
    have hFG:labPhysicalSupport R (fun η=>F η*G η):=fun η ξ h=>by change F η*G η=F ξ*G ξ;rw [hF η ξ h,hG η ξ h]
    rw [labDirectionPairing_zero ρ hρ hρ1 R L z hR hL (hZ z hz) (fun η=>F η*G η) hFG (hFM.mul hGM) (C*D) (fun η=>by rw [abs_mul];exact mul_le_mul (hFC _) (hGD _) (abs_nonneg _) hC0),add_zero]
    exact labAdjoint_directionShift R L z (hZ z hz) F hF (fun f=>∫η,f η∂μ) (integral_zero _ _) G
  rw [Finset.sum_congr rfl hterm]
  have hterm2:∀z∈S,(∫η,reversedLineRate p z*∑u∈Finset.Icc (-(R+L)) (R+L),G η*(F (labArrowUpdate η u z)-F η)∂μ)=
    p (-z)*∑u∈Finset.Icc (-(R+L)) (R+L),∫η,G η*(F (labArrowUpdate η u z)-F η)∂μ:=by
    intro z hz;rw [integral_const_mul,integral_finset_sum _ (fun u _=>hJ u z)];rfl
  rw [Finset.sum_congr rfl hterm2]
  apply Finset.sum_bij (fun z _=>-z)
  · intro z hz;exact (hSym z).mp hz
  · intro z hz w hw h;omega
  · intro z hz;exact ⟨-z,(hSym z).mp hz,neg_neg z⟩
  · intro z hz;simp
#print axioms labArrowUpdate_farEndpoints
#print axioms labAdjoint_directionShift
#print axioms labEnvGenerator_adjoint
end
end ASEP1D
