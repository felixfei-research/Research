import ChasmanConvexCellSegment

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3500000

private theorem continuous_integrable_on_cell {d:ℕ} {S:Set (Fin d→ℝ)}
    (hb:Bornology.IsBounded S) {f:(Fin d→ℝ)→ℝ} (hf:Continuous f):
    IntegrableOn f (S) volume:=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

private lemma cell_half_segment_integrable_product {d:ℕ} {S:Set (Fin d→ℝ)} (hb:Bornology.IsBounded S) (g:(Fin d→ℝ)→ℝ) (hg:Continuous g):
    Integrable (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2))
      (((volume.restrict (S)).prod (volume.restrict (S))).prod
        (volume.restrict (Ioc (0:ℝ) (1/2)))):=by
  have hc:Continuous (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2)):=by
    apply hg.comp
    unfold plateSegment
    fun_prop
  rw [Measure.prod_restrict,Measure.prod_restrict]
  have hK: IsCompact (closure (S)):=hb.isCompact_closure
  exact (hc.continuousOn.integrableOn_compact ((hK.prod hK).prod isCompact_Icc)).mono_set
    (prod_mono (prod_mono subset_closure subset_closure) Ioc_subset_Icc_self)

private lemma cell_pair_members_ae {d:ℕ} {S:Set (Fin d→ℝ)} (hS:MeasurableSet S):
    ∀ᵐ z:(Fin d→ℝ)×(Fin d→ℝ) ∂((volume.restrict (S)).prod (volume.restrict (S))),
      z.1∈S ∧ z.2∈S:=by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (hS.prod hS)

/-- Integrating the first half segment over both endpoints has an
explicit upper bound by the actual gradient mass times ball volume. -/
theorem cell_half_segment_product_bound {d:ℕ} {S:Set (Fin d→ℝ)} (hConv:Convex ℝ S) (hS:MeasurableSet S) (hb:Bornology.IsBounded S)
    (g:(Fin d→ℝ)→ℝ) (hg:Continuous g) (hgn:∀x,0≤g x):
    let μ:=volume.restrict (S)
    (∫ z:(Fin d→ℝ)×(Fin d→ℝ),(∫ t in Ioc (0:ℝ) (1/2),g (plateSegment z.1 z.2 t)) ∂μ.prod μ)≤
      (1/2)*(2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (S)
  let ν:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (1/2))
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  letI:IsFiniteMeasure ν:=⟨by dsimp [ν];rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  intro μ'
  change (∫ z:(Fin d→ℝ)×(Fin d→ℝ),∫ t,g (plateSegment z.1 z.2 t) ∂ν ∂μ.prod μ)≤
    (1/2)*(2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ)
  have hH:=cell_half_segment_integrable_product hb g hg
  change Integrable (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2)) ((μ.prod μ).prod ν) at hH
  rw [integral_integral_swap hH]
  have hIn:∀ᵐ t∂ν,(∫ z:(Fin d→ℝ)×(Fin d→ℝ),g (plateSegment z.1 z.2 t) ∂μ.prod μ)≤
      (2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hH.prod_left_ae] with t ht hIt
    change t∈Ioc (0:ℝ) (1/2) at ht
    change Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>g (plateSegment z.1 z.2 t)) (μ.prod μ) at hIt
    rw [integral_prod_symm _ hIt]
    have hUpper:∀ᵐ y∂μ,(∫ x,g (plateSegment x y t) ∂μ)≤(2:ℝ)^d*(∫ x,g x ∂μ):=by
      filter_upwards [ae_restrict_mem hS] with y hy
      exact actual_convex_contraction_integral hConv hb ht.1.le ht.2 hy g hg hgn
    have H:=integral_mono_ae hIt.integral_prod_right (integrable_const ((2:ℝ)^d*(∫ x,g x ∂μ))) hUpper
    rw [integral_const,smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have H:=integral_mono_ae hH.integral_prod_right
    (integrable_const ((2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ))) hIn
  rw [integral_const,smul_eq_mul] at H
  have hvol:ν.real univ=1/2:=by
    dsimp [ν];rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Ioc];norm_num
  rw [hvol] at H
  exact H.trans_eq (by ring)

/-- Genuine smooth-function Poincaré variance estimate on each ball of
radius 0<R≤1, with controlled dimension constant from integrated
straight segments, not an assumed Poincaré theorem. -/
theorem smooth_convex_cell_variance_poincare {d:ℕ} {S:Set (Fin d→ℝ)} (hConv:Convex ℝ S) (hS:MeasurableSet S) (hb:Bornology.IsBounded S)
    {δ:ℝ} (hδ:0≤δ) (hdiam:∀ x∈S,∀ y∈S,actualRadius (y-x)≤δ)
    (F:(Fin d→ℝ)→ℝ) (hF:ContDiff ℝ 1 F):
    let μ:=volume.restrict (S)
    let V:=μ.real univ
    V*(∫ x,F x^2 ∂μ)-(∫ x,F x ∂μ)^2≤
      (δ^2/2)*(2:ℝ)^d*V*(∫ x,plateGradientEnergy F x ∂μ):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (S)
  let ν:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (1/2))
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  letI:IsFiniteMeasure ν:=⟨by dsimp [ν];rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  let g:=plateGradientEnergy F
  have hg:Continuous g:=plateGradientEnergy_continuous hF
  have hgn:∀x,0≤g x:=plateGradientEnergy_nonneg F
  intro μ' V
  change μ.real univ*(∫ x,F x^2 ∂μ)-(∫ x,F x ∂μ)^2≤
    (δ^2/2)*(2:ℝ)^d*μ.real univ*(∫ x,g x ∂μ)
  have hH:=cell_half_segment_integrable_product hb g hg
  change Integrable (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2)) ((μ.prod μ).prod ν) at hH
  let A:(Fin d→ℝ)×(Fin d→ℝ)→ℝ:=fun z=>∫ t,g (plateSegment z.1 z.2 t) ∂ν
  have hA:Integrable A (μ.prod μ):=hH.integral_prod_left
  have hAs:Integrable (fun z=>A (Prod.swap z)) (μ.prod μ):=hA.swap
  have hD:Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>(F z.1-F z.2)^2) (μ.prod μ):=by
    dsimp [μ]
    rw [Measure.prod_restrict]
    have hK: IsCompact (closure (S)):=hb.isCompact_closure
    have H:Continuous (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>(F z.1-F z.2)^2):=((hF.continuous.comp continuous_fst).sub
      (hF.continuous.comp continuous_snd)).pow 2
    exact (H.continuousOn.integrableOn_compact (hK.prod hK)).mono_set (prod_mono subset_closure subset_closure)
  have hI:∀ᵐ z∂μ.prod μ,(F z.1-F z.2)^2≤δ^2*A z+δ^2*A (Prod.swap z):=by
    filter_upwards [cell_pair_members_ae hS] with z hz
    exact smooth_cell_pair_segment_bound hF hδ (hdiam z.1 hz.1 z.2 hz.2)
  have H:=integral_mono_ae hD ((hA.const_mul (δ^2)).add (hAs.const_mul (δ^2))) hI
  simp only [Pi.add_apply] at H
  rw [integral_add (hA.const_mul (δ^2)) (hAs.const_mul (δ^2)),integral_const_mul,integral_const_mul,
    integral_prod_swap A] at H
  have hHalf:=cell_half_segment_product_bound hConv hS hb g hg hgn
  change (∫ z,A z ∂μ.prod μ)≤(1/2)*(2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ) at hHalf
  have hf:MemLp F 2 μ:=by
    apply (memLp_two_iff_integrable_sq hF.continuous.aestronglyMeasurable).2
    exact ((hF.continuous.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have HV:=plate_pair_integral_variance F hf
  change (∫ z:(Fin d→ℝ)×(Fin d→ℝ),(F z.1-F z.2)^2 ∂μ.prod μ)=
    2*μ.real univ*(∫ x,F x^2 ∂μ)-2*(∫ x,F x ∂μ)^2 at HV
  rw [HV] at H
  have hh:=mul_le_mul_of_nonneg_left hHalf (sq_nonneg δ)
  linarith only [H,hh]

#print axioms smooth_convex_cell_variance_poincare
end
end ChasmanFreePlate
