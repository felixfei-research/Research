import GranularFiller

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace GranularLocal

noncomputable def negSphere : UnitSphere ≃ᵐ UnitSphere where
  toFun n := ⟨-n.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp n.property)⟩
  invFun n := ⟨-n.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp n.property)⟩
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)
  measurable_toFun := (measurable_subtype_coe.neg).subtype_mk
  measurable_invFun := (measurable_subtype_coe.neg).subtype_mk

theorem cone_preimage_neg (s : Set UnitSphere) :
    Ioo (0:ℝ) 1 • ((↑) '' ((negSphere : UnitSphere→UnitSphere) ⁻¹' s)) =
    (Neg.neg : Vel→Vel) ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s)) := by
  ext z
  change (_ : Set Vel) z ↔ _
  constructor
  · rintro ⟨r,hr,_,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨r,hr,-n.val,⟨negSphere n,hn,rfl⟩,smul_neg _ _⟩
  · intro h
    change -z∈Ioo (0:ℝ) 1 • ((↑) '' s) at h
    rcases h with ⟨r,hr,_,⟨n,hn,rfl⟩,he⟩
    refine ⟨r,hr,-n.val,⟨negSphere n,?_,rfl⟩,?_⟩
    · change negSphere (negSphere n)∈s
      simpa [negSphere] using hn
    · change r • (-n.val)=z
      change r • n.val=-z at he
      rw [smul_neg,he,neg_neg]

theorem physical_area_antipodal : MeasurePreserving negSphere physicalArea physicalArea := by
  refine ⟨negSphere.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply negSphere.measurable hs]
  unfold physicalArea
  rw [Measure.toSphere_apply' _ (negSphere.measurable hs),Measure.toSphere_apply' _ hs,cone_preimage_neg]
  congr 1
  have hm : Measure.map (Neg.neg : Vel→Vel) (volume : Measure Vel)=volume := by
    have hh := Measure.map_addHaar_smul (volume : Measure Vel) (show (-1:ℝ)≠0 by norm_num)
    simpa using hh
  rw [← measurableEmbedding_neg.map_apply,hm]

theorem collisionKernel_antipodal_swap (e : ℝ) (φ : Vel→ℝ) (v w : Vel) (n : UnitSphere) :
    collisionKernel e φ w v (impactOfSphere (negSphere n)) =
      collisionKernel e φ v w (impactOfSphere n) := by
  unfold collisionKernel kick
  change max 0 ⟪w-v,-n.val⟫*(φ (w-((((1+e)/2)*⟪w-v,-n.val⟫) • (-n.val)))+
    φ (v+((((1+e)/2)*⟪w-v,-n.val⟫) • (-n.val)))-φ w-φ v) = _
  have hh : ⟪w-v,-n.val⟫=⟪v-w,n.val⟫ := by simp [inner_sub_left]
  rw [hh]
  simp only [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  change _ = max 0 ⟪v-w,n.val⟫*(φ (v-((((1+e)/2)*⟪v-w,n.val⟫) • n.val))+
    φ (w+((((1+e)/2)*⟪v-w,n.val⟫) • n.val))-φ v-φ w)
  ring

theorem physical_angular_pair_symm (e : ℝ) (φ : Vel→ℝ) (v w : Vel) :
    physicalAngularPair e φ v w = physicalAngularPair e φ w v := by
  unfold physicalAngularPair
  rw [← physical_area_antipodal.integral_comp' (fun n => collisionKernel e φ w v (impactOfSphere n))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun n => (collisionKernel_antipodal_swap e φ v w n).symm))

end GranularLocal
