import LuRowlettActualMeanVariance
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

abbrev rectangleMeasure (a b c d:ℝ) : Measure (ℝ×ℝ) :=
  ((volume:Measure ℝ).restrict (Ioo a b)).prod ((volume:Measure ℝ).restrict (Ioo c d))

theorem rectangleMeasureReal (a b c d:ℝ) (hab:a≤b) (hcd:c≤d):
    (rectangleMeasure a b c d).real univ=(b-a)*(d-c) := by
  rw [Measure.real_def,show (univ:Set (ℝ×ℝ))=(univ:Set ℝ)×ˢ(univ:Set ℝ) by simp,
    Measure.prod_prod,ENNReal.toReal_mul]
  rw [Measure.restrict_apply MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,univ_inter,
    ←Measure.real_def,←Measure.real_def,Real.volume_real_Ioo_of_le hab,Real.volume_real_Ioo_of_le hcd]

theorem continuousRectangleMemLp (f:ℝ×ℝ→ℝ) (a b c d:ℝ)
    (hf:ContinuousOn f (Icc a b ×ˢ Icc c d)) : MemLp f 2 (rectangleMeasure a b c d) := by
  rw [show rectangleMeasure a b c d=(volume:Measure (ℝ×ℝ)).restrict (Ioo a b×ˢ Ioo c d) by
    unfold rectangleMeasure;exact Measure.prod_restrict _ _]
  apply (integrable_norm_rpow_iff ((hf.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
    (measurableSet_Ioo.prod measurableSet_Ioo)) (by norm_num) (by norm_num)).1
  have hi:IntegrableOn (fun p=>‖f p‖^2) (Icc a b×ˢ Icc c d) volume:=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (hf.norm.pow 2)
  simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hi.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- Mean-zero Poincaré on a genuine bounded rectangle, with explicit
2 times the squared side lengths, derived from two coordinate FTC bounds
and the product-measure variance formula. -/
theorem actualRectanglePoincare (f dx dy:ℝ×ℝ→ℝ) (a b c d:ℝ) (hab:a<b) (hcd:c<d)
    (hf:ContinuousOn f (Icc a b×ˢ Icc c d))
    (hdx:ContinuousOn dx (Icc a b×ˢ Icc c d)) (hdy:ContinuousOn dy (Icc a b×ˢ Icc c d))
    (hx:∀ x∈Icc a b,∀ y∈Icc c d,HasDerivAt (fun t=>f (t,y)) (dx (x,y)) x)
    (hy:∀ x∈Icc a b,∀ y∈Icc c d,HasDerivAt (fun t=>f (x,t)) (dy (x,y)) y) :
    (∫ p,‖f p-(∫ q,f q ∂rectangleMeasure a b c d)/((b-a)*(d-c))‖^2 ∂rectangleMeasure a b c d)≤
      2*(b-a)^2*(∫ p,‖dx p‖^2 ∂rectangleMeasure a b c d)+
      2*(d-c)^2*(∫ p,‖dy p‖^2 ∂rectangleMeasure a b c d) := by
  let μ:Measure ℝ:=volume.restrict (Ioo a b)
  let ν:Measure ℝ:=volume.restrict (Ioo c d)
  let ρ:=rectangleMeasure a b c d
  have hμ:μ.real univ=b-a:=by simp [μ,measureReal_restrict_apply,Real.volume_real_Ioo_of_le hab.le]
  have hν:ν.real univ=d-c:=by simp [ν,measureReal_restrict_apply,Real.volume_real_Ioo_of_le hcd.le]
  have hρ:ρ.real univ=(b-a)*(d-c):=rectangleMeasureReal a b c d hab.le hcd.le
  have hρp:0<ρ.real univ:=by rw [hρ];exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  letI:IsFiniteMeasure μ:=⟨by simp [μ,Measure.restrict_apply MeasurableSet.univ,Real.volume_Ioo]⟩
  letI:IsFiniteMeasure ν:=⟨by simp [ν,Measure.restrict_apply MeasurableSet.univ,Real.volume_Ioo]⟩
  letI:IsFiniteMeasure ρ:=by change IsFiniteMeasure (μ.prod ν);infer_instance
  have hfLp:=continuousRectangleMemLp f a b c d hf
  have hxLp:=continuousRectangleMemLp dx a b c d hdx
  have hyLp:=continuousRectangleMemLp dy a b c d hdy
  have hIx:Integrable (fun p=>‖dx p‖^2) ρ:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hxLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hIy:Integrable (fun p=>‖dy p‖^2) ρ:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hyLp.integrable_norm_rpow (by norm_num) (by norm_num)
  let A:=fun y=>∫ x,‖dx (x,y)‖^2 ∂μ
  let B:=fun x=>∫ y,‖dy (x,y)‖^2 ∂ν
  have hA:Integrable A ν:=hIx.integral_prod_right
  have hB:Integrable B μ:=hIy.integral_prod_left
  have hAρ:Integrable (fun p:ℝ×ℝ=>A p.2) ρ:=hA.comp_snd μ
  have hBρ:Integrable (fun p:ℝ×ℝ=>B p.1) ρ:=hB.comp_fst ν
  have hAe:(∫ p:ℝ×ℝ,A p.2 ∂ρ)=(b-a)*(∫ p,‖dx p‖^2 ∂ρ):=by
    change (∫ p:ℝ×ℝ,A p.2 ∂μ.prod ν)=_
    have he:=integral_prod_mul (μ:=μ) (ν:=ν) (fun _:ℝ=>(1:ℝ)) A
    simp only [one_mul,integral_const,smul_eq_mul,mul_one,hμ] at he
    rw [he]
    have hAX:=integral_prod_symm _ hIx
    exact congrArg (fun t=>(b-a)*t) hAX.symm
  have hBe:(∫ p:ℝ×ℝ,B p.1 ∂ρ)=(d-c)*(∫ p,‖dy p‖^2 ∂ρ):=by
    change (∫ p:ℝ×ℝ,B p.1 ∂μ.prod ν)=_
    have he:=integral_prod_mul (μ:=μ) (ν:=ν) B (fun _:ℝ=>(1:ℝ))
    simp only [mul_one,integral_const,smul_eq_mul,mul_one,hν] at he
    rw [he]
    have hBY:=integral_prod _ hIy
    rw [←hBY,mul_comm]
  have hae:∀ᵐ p∂ρ,p∈Ioo a b×ˢ Ioo c d:=by
    change ∀ᵐ p∂μ.prod ν,_
    rw [show μ.prod ν=(volume:Measure (ℝ×ℝ)).restrict (Ioo a b×ˢ Ioo c d) from Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hpq:∀ p∈Ioo a b×ˢ Ioo c d,∀ q∈Ioo a b×ˢ Ioo c d,
      ‖f p-f q‖^2≤2*(b-a)*A p.2+2*(d-c)*B q.1:=by
    intro p hp q hq
    have hx1:=actualIntervalDifferenceSquareBound (fun x=>f (x,p.2)) (fun x=>dx (x,p.2)) a b hab.le
      (hdx.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx=>⟨hx,Ioo_subset_Icc_self hp.2⟩))
      (fun x hx' => hx x hx' p.2 (Ioo_subset_Icc_self hp.2)) p.1 q.1
      (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hq.1)
    have hy1:=actualIntervalDifferenceSquareBound (fun y=>f (q.1,y)) (fun y=>dy (q.1,y)) c d hcd.le
      (hdy.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy=>⟨Ioo_subset_Icc_self hq.1,hy⟩))
      (fun y hy' => hy q.1 (Ioo_subset_Icc_self hq.1) y hy') p.2 q.2
      (Ioo_subset_Icc_self hp.2) (Ioo_subset_Icc_self hq.2)
    change ‖f p-f (q.1,p.2)‖^2≤(b-a)*A p.2 at hx1
    change ‖f (q.1,p.2)-f q‖^2≤(d-c)*B q.1 at hy1
    simp only [Real.norm_eq_abs,sq_abs] at hx1 hy1 ⊢
    nlinarith [sq_nonneg (f p-f (q.1,p.2)-(f (q.1,p.2)-f q))]
  let k:ℝ:=(∫ q,f q ∂ρ)/ρ.real univ
  let m:=ρ.real univ
  have hpt:∀ p∈Ioo a b×ˢ Ioo c d,
      ‖f p-k‖^2≤2*(b-a)*A p.2+
        (2*(d-c)^2*(∫ q,‖dy q‖^2 ∂ρ))/m:=by
    intro p hp
    have hM:=actualMeanSquareDifferenceBound ρ f hfLp hρp p
    change ‖f p-k‖^2≤(∫ q,‖f p-f q‖^2 ∂ρ)/m at hM
    have hI:Integrable (fun q=>‖f p-f q‖^2) ρ:=by
      simpa [ENNReal.toReal_ofNat,Real.rpow_two] using ((memLp_const (f p)).sub hfLp).integrable_norm_rpow (by norm_num) (by norm_num)
    have hb:∀ᵐ q∂ρ,‖f p-f q‖^2≤2*(b-a)*A p.2+2*(d-c)*B q.1:=hae.mono (fun q hq=>hpq p hp q hq)
    have hD:Integrable (fun q:ℝ×ℝ=>2*(d-c)*B q.1) ρ:=hBρ.const_mul _
    have hC:Integrable (fun _:ℝ×ℝ=>2*(b-a)*A p.2) ρ:=integrable_const _
    have hi: (∫ q,‖f p-f q‖^2 ∂ρ)≤m*(2*(b-a)*A p.2)+2*(d-c)^2*(∫ q,‖dy q‖^2 ∂ρ):=by
      refine (integral_mono_ae hI (hC.add hD) hb).trans_eq ?_
      have he:=integral_add hC hD
      simp only [Pi.add_apply,integral_const,smul_eq_mul,integral_const_mul,hBe] at he
      change (∫ q:ℝ×ℝ,2*(b-a)*A p.2+2*(d-c)*B q.1 ∂ρ)=_
      rw [he]
      unfold m;ring
    apply hM.trans
    have hm:m≠0:=ne_of_gt hρp
    exact (div_le_div_of_nonneg_right hi hρp.le).trans_eq (by field_simp [hm];ring)
  have hL:Integrable (fun p=>‖f p-k‖^2) ρ:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (hfLp.sub (memLp_const k)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hP:Integrable (fun p:ℝ×ℝ=>2*(b-a)*A p.2) ρ:=hAρ.const_mul _
  have hcI:Integrable (fun _:ℝ×ℝ=> (2*(d-c)^2*(∫ q,‖dy q‖^2 ∂ρ))/m) ρ:=integrable_const _
  rw [←hρ]
  change (∫ p,‖f p-k‖^2 ∂ρ)≤_
  refine (integral_mono_ae hL (hP.add hcI) (hae.mono fun p hp=>hpt p hp)).trans_eq ?_
  have he:=integral_add hP hcI
  simp only [Pi.add_apply,integral_const,smul_eq_mul,integral_const_mul,hAe] at he
  change (∫ p:ℝ×ℝ,2*(b-a)*A p.2+(2*(d-c)^2*(∫ q,‖dy q‖^2 ∂ρ))/m ∂ρ)=_
  rw [he]
  change 2*(b-a)*((b-a)*(∫ p,‖dx p‖^2 ∂ρ))+m*(2*(d-c)^2*(∫ q,‖dy q‖^2 ∂ρ)/m)=_
  have hm:m≠0:=ne_of_gt hρp
  field_simp [hm] <;> ring

#print axioms actualRectanglePoincare
end
end LuRowlettLogPotential
