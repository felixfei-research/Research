import RobinProductL2Moment
import RobinStripPhysicalMoments
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1900000
theorem strip_flux_scalar (J:Set ℝ) (a b k:ℝ) (V X:Lp ℝ 2 (volume:Measure (Point 2))) (A B:ℝ→ℝ)
    (hAm:Measurable A) (hA:MemLp A 2 volume) (hB:MemLp B 2 volume)
    (hRank:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=A p.1*stripCosCut k p.2)
    (hMom:∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      (∫ y in Ioo (0:ℝ) 1,stripCos k y*X (stripCoordinates a b (x,y)))=stripCosMass k*B x)
    {g:ℝ→ℝ} (hg:Measurable g) {C:ℝ} (hC:0≤C) (hGb:∀ x,|g x|≤C) (hgS:Function.support g⊆J):
    (∫ z,g (euclideanX z)*V z*X z)=stripCosMass k*(∫ x,g x*A x*B x) := by
  let S:=stripCoordinates a b
  let P (p:ℝ×ℝ):=X (S p)
  let η:=stripCosCut k
  let f (x:ℝ):=g x*A x
  have hp:MemLp P 2 volume:=(Lp.memLp X).comp_measurePreserving (strip_coordinates_preserving a b)
  have hPm:Measurable P:=(Lp.stronglyMeasurable X).measurable.comp S.measurable
  have hη:Measurable η:=(strip_cos_smooth k).continuous.measurable.indicator measurableSet_Ioo
  have hηL:MemLp η 2 volume:=by
    apply (memLp_indicator_iff_restrict measurableSet_Ioo).2
    apply MemLp.of_bound (strip_cos_smooth k).continuous.aestronglyMeasurable 1
    exact ae_of_all _ fun y=>Real.abs_cos_le_one _
  have hf:MemLp f 2 volume:=by
    apply (hA.const_mul C).mono (hg.mul hAm).aestronglyMeasurable
    exact ae_of_all _ fun x=>by change ‖g x*A x‖≤‖C*A x‖;rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hC];exact mul_le_mul_of_nonneg_right (hGb x) (abs_nonneg _)
  have H:=product_moment_pairing hPm hp hη hηL (hg.mul hAm) hf
  rw [←(strip_coordinates_preserving a b).integral_comp S.measurableEmbedding (fun z=>g (euclideanX z)*V z*X z)]
  have hE:(∫ p:ℝ×ℝ,g (euclideanX (S p))*V (S p)*X (S p))=∫ p:ℝ×ℝ,f p.1*η p.2*P p:=by
    apply integral_congr_ae
    filter_upwards [hRank] with p hp
    change g (euclideanX (S p))*V (S p)*X (S p)=_
    rw [hp]
    have hX:euclideanX (S p)=p.1:=by rcases p with ⟨x,y⟩;rw [strip_coordinates_apply,planeCart_x]
    rw [hX]
    change g p.1*(A p.1*η p.2)*P p=f p.1*η p.2*P p
    unfold f;ring
  change (∫ p:ℝ×ℝ,g (euclideanX (S p))*V (S p)*X (S p))=_
  rw [hE,H,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hMom] with x hx
  change f x*productMoment P η x=_
  by_cases hX:x∈J
  · have hEq:productMoment P η x=∫ y in Ioo (0:ℝ) 1,stripCos k y*X (S (x,y)):=by
      unfold productMoment
      rw [←integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by change η y*P (x,y)=_;by_cases hy:y∈Ioo (0:ℝ) 1 <;> simp [η,stripCosCut,hy,P]
    rw [hEq,hx hX];unfold f;ring
  · have h0:g x=0:=Function.notMem_support.mp (fun h=>hX (hgS h))
    simp [f,h0]
theorem strip_wronskian_zero (J:Set ℝ) (hJ:IsOpen J) (a b k:ℝ) (hk:0≤k) (hk':k≤Real.pi)
    (V X:Fin 2→Lp ℝ 2 (volume:Measure (Point 2))) (A B:Fin 2→ℝ→ℝ)
    (hAm:∀ i,Measurable (A i)) (hA:∀ i,MemLp (A i) 2 volume) (hB:∀ i,MemLp (B i) 2 volume)
    (hRank:∀ i,∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V i (stripCoordinates a b p)=A i p.1*stripCosCut k p.2)
    (hMom:∀ i,∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      (∫ y in Ioo (0:ℝ) 1,stripCos k y*X i (stripCoordinates a b (x,y)))=stripCosMass k*B i x)
    (hFlux:∀ g:ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→tsupport g⊆J→
      (∫ z,g (euclideanX z)*V 0 z*X 1 z)=(∫ z,g (euclideanX z)*V 1 z*X 0 z)):
    ∀ᵐ x ∂volume.restrict J,A 0 x*B 1 x-A 1 x*B 0 x=0 := by
  let F (x:ℝ):=A 0 x*B 1 x-A 1 x*B 0 x
  have hI:Integrable F volume:=((hA 0).integrable_mul (hB 1)).sub ((hA 1).integrable_mul (hB 0))
  have H:=hJ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hI.locallyIntegrable.locallyIntegrableOn J) (fun g hg hgc hgS=>by
    obtain ⟨C,hC,hGb⟩:=continuous_compact_abs_bound hg.continuous hgc
    have H:=hFlux g hg hgc hgS
    rw [strip_flux_scalar J a b k (V 0) (X 1) (A 0) (B 1) (hAm 0) (hA 0) (hB 1) (hRank 0) (hMom 1) hg.continuous.measurable hC hGb ((subset_tsupport _).trans hgS),
      strip_flux_scalar J a b k (V 1) (X 0) (A 1) (B 0) (hAm 1) (hA 1) (hB 0) (hRank 1) (hMom 0) hg.continuous.measurable hC hGb ((subset_tsupport _).trans hgS)] at H
    have He:=mul_left_cancel₀ (strip_cos_mass_pos hk hk').ne' H
    have hI1:Integrable (fun x=>g x*(A 0 x*B 1 x)) volume:=((hA 0).integrable_mul (hB 1)).bdd_mul' hg.continuous.aestronglyMeasurable (ae_of_all _ fun x=>by simpa using hGb x)
    have hI2:Integrable (fun x=>g x*(A 1 x*B 0 x)) volume:=((hA 1).integrable_mul (hB 0)).bdd_mul' hg.continuous.aestronglyMeasurable (ae_of_all _ fun x=>by simpa using hGb x)
    change (∫ x,g x*(A 0 x*B 1 x-A 1 x*B 0 x))=0
    simp_rw [mul_sub]
    rw [integral_sub hI1 hI2]
    have hE (i j:Fin 2):(∫ x,g x*(A i x*B j x))=∫ x,g x*A i x*B j x:=by apply integral_congr_ae;exact ae_of_all _ fun x=>by ring
    rw [hE,hE,He,sub_self])
  exact (ae_restrict_iff' hJ.measurableSet).mpr H
#print axioms strip_flux_scalar
#print axioms strip_wronskian_zero
end RobinFull
