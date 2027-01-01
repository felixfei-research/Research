import RobinWallShellParam
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)] {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1500000
def wallSampleMeasure (dim : ℕ) [Nontrivial (Point dim)] : Measure (Sphere dim × ℝ) :=
  (sphereMeasure dim).prod ((volume : Measure ℝ).restrict (Ioo 0 1))
instance : IsFiniteMeasure (wallSampleMeasure dim) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp [Real.volume_Ioo]⟩
  unfold wallSampleMeasure
  infer_instance

theorem weighted_wall_volume_derivative (K : Region dim) (hc : (0:Point dim)∈K.carrier)
    (hd : 0<dim) (D : ℝ→Region dim) (hD : ∀ t,(0:Point dim)∈(D t).carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j})
    (hv0 : ∀ j,0≤v j) (hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(D t).carrier={z | ∀ j,L j z<b j+t*v j})
    (S : Sphere dim→ℝ) (hS : Measurable S)
    (ha : ∀ᵐ θ ∂sphereMeasure dim,∀ j,L j θ.val/b j=radialGauge K 0 θ.val→v j/b j=S θ)
    {F : Point dim→ℝ} (hF : Continuous F) :
    Tendsto (fun t : ℝ=>((∫ x in (D t).carrier,F x)-(∫ x in K.carrier,F x))/t)
      (𝓝[>](0:ℝ)) (𝓝 (∫ θ : Sphere dim,radialRadius K 0 θ^dim*S θ*F (radialRadius K 0 θ•θ.val) ∂sphereMeasure dim)) := by
  obtain ⟨R,hR,hRb⟩:=region_radius_bound K (0:Point dim)
  have hR' (θ : Sphere dim) : radialRadius K 0 θ≤R := radial_radius_uniform_upper K hc hRb θ
  let M:=max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j=>v j/b j))
  have hM : 0≤M := le_max_left _ _
  have hv (j : ι) : 0≤v j ∧ v j≤M*b j := ⟨hv0 j,(div_le_iff₀ (hb j)).mp
    ((Finset.le_sup' (fun i=>v i/b i) (Finset.mem_univ j)).trans (le_max_right _ _))⟩
  have hDb : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ j,0<b j+t*v j := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0)] with t ht j
    exact (hb j).trans_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt ht) (hv0 j)))
  let B := (1+M)*R
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨N,hN⟩:=((isCompact_closedBall (0:Point dim) B).image hF).isBounded.exists_norm_le
  let C := M*R*B^(dim-1)*max N 0
  have hC : 0≤C := by dsimp [C]; positivity
  let r (t : ℝ) (θ : Sphere dim) (q : ℝ) := radialRadius K 0 θ+
    (radialRadius (D t) 0 θ-radialRadius K 0 θ)*q
  let G (t : ℝ) (p : Sphere dim × ℝ) := ((radialRadius (D t) 0 p.1-radialRadius K 0 p.1)/t)*
    (r t p.1 p.2)^(dim-1)*F (r t p.1 p.2•p.1.val)
  let G₀ (p : Sphere dim × ℝ) := radialRadius K 0 p.1^dim*S p.1*F (radialRadius K 0 p.1•p.1.val)
  have hrcont (t : ℝ) : Continuous (fun p : Sphere dim × ℝ=>r t p.1 p.2) :=
    ((radial_radius_continuous K hc).comp continuous_fst).add
      ((((radial_radius_continuous (D t) (hD t)).comp continuous_fst).sub ((radial_radius_continuous K hc).comp continuous_fst)).mul continuous_snd)
  have hGc (t : ℝ) : Measurable (G t) := by
    have H : Continuous (fun p : Sphere dim × ℝ=> ((radialRadius (D t) 0 p.1-radialRadius K 0 p.1)/t)) :=
      (((radial_radius_continuous (D t) (hD t)).comp continuous_fst).sub ((radial_radius_continuous K hc).comp continuous_fst)).div_const _
    exact ((H.mul ((hrcont t).pow _)).mul (hF.comp ((hrcont t).smul (continuous_subtype_val.comp continuous_fst)))).measurable
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ θ (q : ℝ),q∈Ioo (0:ℝ) 1→‖G t (θ,q)‖≤C := by
    filter_upwards [hDc,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t hDt ht ht1 θ q hq
    have ht0 : 0<t:=ht
    have ht1' : t≤1:=ht1.le
    have H := wall_radius_variation_bound K hc (D t) (hD t) L b v hb hK ht0 hM hv hDt θ
    let x := radialRadius (D t) 0 θ
    let y := radialRadius K 0 θ
    have hx : 0≤x := (radial_radius_pos (D t) (hD t) θ).le
    have hy : 0≤y := (radial_radius_pos K hc θ).le
    have hxy : y≤x:=H.1
    have hxd : x-y≤t*M*R := by
      have H1 := mul_le_mul_of_nonneg_left (hR' θ) (mul_nonneg ht0.le hM)
      nlinarith [H.2]
    have hxB : x≤B := H.2.trans (mul_le_mul
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ht1') hM] : 1+t*M≤1+M) (hR' θ) hy (by linarith))
    have hq' : 0≤q ∧ q≤1:=⟨hq.1.le,hq.2.le⟩
    have hrad : 0≤r t θ q ∧ r t θ q≤B := by
      change 0≤y+(x-y)*q ∧ y+(x-y)*q≤B
      refine ⟨add_nonneg hy (mul_nonneg (sub_nonneg.mpr hxy) hq'.1),?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hq'.2)]
    have hDiff : 0≤(x-y)/t ∧ (x-y)/t≤M*R := ⟨div_nonneg (sub_nonneg.mpr hxy) ht0.le,
      (div_le_iff₀ ht0).mpr (by nlinarith only [hxd])⟩
    have hz : r t θ q•θ.val∈closedBall (0:Point dim) B := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hrad.1,sphere_norm, mul_one]
      exact hrad.2
    have hfbd : ‖F (r t θ q•θ.val)‖≤max N 0 := (hN _ (mem_image_of_mem F hz)).trans (le_max_left _ _)
    change |((x-y)/t)*(r t θ q)^(dim-1)*F (r t θ q•θ.val)|≤C
    rw [abs_mul,abs_mul,abs_of_nonneg hDiff.1,abs_of_nonneg (pow_nonneg hrad.1 _)]
    exact mul_le_mul (mul_le_mul hDiff.2 (pow_le_pow_left₀ hrad.1 hrad.2 _) (pow_nonneg hrad.1 _) (by positivity))
      hfbd (abs_nonneg _) (by positivity)
  have hpt : ∀ᵐ p ∂wallSampleMeasure dim,Tendsto (fun t=>G t p) (𝓝[>](0:ℝ)) (𝓝 (G₀ p)) := by
    have hA : ∀ᵐ p : Sphere dim×ℝ ∂wallSampleMeasure dim,∀ j,L j p.1.val/b j=radialGauge K 0 p.1.val→v j/b j=S p.1 := by
      unfold wallSampleMeasure
      exact Measure.quasiMeasurePreserving_fst.ae ha
    filter_upwards [hA] with p hp
    obtain ⟨θ,q⟩ := p
    have H := wall_radius_variation_affine K hc D hD L b v hb hK hDb hDc θ hp
    have H1 := wall_radius_variation_limit K hc D hD L b v hb hK hDb hDc θ hp
    have hr0 : Tendsto (fun t=>r t θ q) (𝓝[>](0:ℝ)) (𝓝 (radialRadius K 0 θ)) := by
      have H' : Tendsto (fun t : ℝ=>radialRadius K 0 θ*(1+ t*S θ)) (𝓝[>](0:ℝ)) (𝓝 (radialRadius K 0 θ)) :=
        (show Tendsto (fun t : ℝ=>radialRadius K 0 θ*(1+t*S θ)) (𝓝 0) (𝓝 (radialRadius K 0 θ)) from by
          have hd : Continuous (fun t : ℝ=>radialRadius K 0 θ*(1+t*S θ)):=by fun_prop
          have hh := hd.continuousAt (x:=0)
          exact (by simpa only [zero_mul,add_zero,mul_one] using hh.tendsto)).mono_left nhdsWithin_le_nhds
      have H'' := H'.congr' (H.mono fun t ht=>ht.symm)
      have HC : Tendsto (fun _ : ℝ => radialRadius K 0 θ) (𝓝[>](0:ℝ)) (𝓝 (radialRadius K 0 θ)) := tendsto_const_nhds
      have H''' := HC.add ((H''.sub HC).mul_const q)
      simpa [r] using H'''
    have HS : Tendsto (fun t=>r t θ q•θ.val) (𝓝[>](0:ℝ)) (𝓝 (radialRadius K 0 θ•θ.val)) := hr0.smul tendsto_const_nhds
    have HF : Tendsto (fun t=>F (r t θ q•θ.val)) (𝓝[>](0:ℝ)) (𝓝 (F (radialRadius K 0 θ•θ.val))) := hF.continuousAt.tendsto.comp HS
    have H2 := (H1.mul (hr0.pow (dim-1))).mul HF
    change Tendsto (fun t=>G t (θ,q)) _ (𝓝 (G₀ (θ,q)))
    have he : radialRadius K 0 θ*S θ*(radialRadius K 0 θ)^(dim-1)*F (radialRadius K 0 θ•θ.val)=G₀ (θ,q) := by
      unfold G₀
      rw [show radialRadius K 0 θ*S θ*radialRadius K 0 θ^(dim-1)=radialRadius K 0 θ^(dim-1)*radialRadius K 0 θ*S θ by ring,
        ←pow_succ,show dim-1+1=dim by omega]
    rwa [he] at H2
  have HT : Tendsto (fun t=>∫ p,G t p ∂wallSampleMeasure dim) (𝓝[>](0:ℝ))
      (𝓝 (∫ p,G₀ p ∂wallSampleMeasure dim)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
    · exact Eventually.of_forall fun t=>(hGc t).aestronglyMeasurable
    · filter_upwards [h0] with t ht
      unfold wallSampleMeasure
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hGc t).norm measurable_const)).2
      exact ae_of_all _ fun θ=>by
        filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with q hq
        exact ht θ q hq
    · exact integrable_const C
    · exact hpt
  -- Subsequent exact sample identities below.
  have hG₀ : Measurable G₀ := by
    unfold G₀
    exact ((((radial_radius_continuous K hc).comp continuous_fst).measurable.pow_const _).mul (hS.comp measurable_fst)).mul
      (hF.measurable.comp (((radial_radius_continuous K hc).comp continuous_fst).smul (continuous_subtype_val.comp continuous_fst)).measurable)
  -- Need integrability: limit of uniformly bounded samples.
  have hG₀bd : ∀ᵐ p ∂wallSampleMeasure dim,‖G₀ p‖≤C := by
    -- bound limit point through pointwise eventual q∈(0,1)
    have hQ : ∀ᵐ p : Sphere dim×ℝ ∂wallSampleMeasure dim,p.2∈Ioo (0:ℝ) 1 := by
      unfold wallSampleMeasure
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hpt,hQ] with p hp hq
    exact le_of_tendsto hp.norm (h0.mono fun t ht=>ht p.1 p.2 hq)
  have hG₀I : Integrable G₀ (wallSampleMeasure dim) := Integrable.of_bound hG₀.aestronglyMeasurable C hG₀bd
  have hGe : (∫ p,G₀ p ∂wallSampleMeasure dim)=∫ θ : Sphere dim,radialRadius K 0 θ^dim*S θ*F (radialRadius K 0 θ•θ.val) ∂sphereMeasure dim := by
    unfold wallSampleMeasure at hG₀I ⊢
    rw [integral_prod _ hG₀I]
    apply integral_congr_ae
    filter_upwards with θ
    change (∫ _ : ℝ,G₀ (θ,0) ∂volume.restrict (Ioo 0 1))=G₀ (θ,0)
    rw [integral_const]
    have hm : ((volume:Measure ℝ).restrict (Ioo 0 1)).real univ=1 := by simp [Measure.real,Real.volume_Ioo]
    rw [hm,one_smul]
  rw [hGe] at HT
  -- Exact weighted sample integral equals volume quotient for positive t.
  apply HT.congr'
  filter_upwards [h0,hDc,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0)] with t hbound hDt ht
  have hI : Integrable (G t) (wallSampleMeasure dim) := by
    apply Integrable.of_bound (hGc t).aestronglyMeasurable C
    unfold wallSampleMeasure
    have Hq : ∀ᵐ p : Sphere dim×ℝ ∂(sphereMeasure dim).prod ((volume:Measure ℝ).restrict (Ioo 0 1)),p.2∈Ioo (0:ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    exact Hq.mono fun p hp=>hbound p.1 p.2 hp
  unfold wallSampleMeasure at hI ⊢
  rw [integral_prod _ hI,polar_region_integral_real (D t) (hD t) hF,polar_region_integral_real K hc hF]
  -- rewrite each inner sample by affine shell parameterization, and subtract the two radial integrals.
  have hInt (P : Region dim) (hP : (0:Point dim)∈P.carrier) :
      Integrable (fun θ : Sphere dim=>∫ r in Ioo (0:ℝ) (radialRadius P 0 θ),r^(dim-1)*F (r•θ.val)) (sphereMeasure dim) := by
    have hI : Integrable (P.carrier.indicator F) := by
      rw [integrable_indicator_iff P.open_carrier.measurableSet]
      exact (cont_memLp_bounded_region P.compactClosure subset_closure P.open_carrier.measurableSet hF).integrable (by norm_num)
    have H := (polar_integrable (0:Point dim) (hF.measurable.indicator P.open_carrier.measurableSet) hI).integral_prod_left
    apply H.congr
    filter_upwards with θ
    rw [polar_radial_real (fun r=>P.carrier.indicator F (0+r•θ.val))]
    rw [←Measure.restrict_restrict_of_subset (show Ioo 0 (radialRadius P 0 θ)⊆Ioi 0 from fun _ h=>h.1),
      ←integral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r^(dim-1)*P.carrier.indicator F (0+r•θ.val)=_
    by_cases h:r<radialRadius P 0 θ
    · rw [indicator_of_mem (show r∈Ioo 0 (radialRadius P 0 θ) from ⟨hr,h⟩),
        indicator_of_mem ((radial_mem_iff P hP θ hr.le).2 h),zero_add]
    · rw [indicator_of_notMem (show r∉Ioo 0 (radialRadius P 0 θ) from fun hh=>h hh.2),
        indicator_of_notMem (show 0+r•θ.val∉P.carrier from fun hh=>h ((radial_mem_iff P hP θ hr.le).1 hh)),mul_zero]
  simp only [zero_add]
  rw [←integral_sub (hInt (D t) (hD t)) (hInt K hc),←integral_div]
  apply integral_congr_ae
  filter_upwards with θ
  let x:=radialRadius (D t) 0 θ
  let y:=radialRadius K 0 θ
  have hxy : y≤x := (wall_radius_variation_bound K hc (D t) (hD t) L b v hb hK ht hM hv hDt θ).1
  have hx : 0<x:=radial_radius_pos (D t) (hD t) θ
  have hy : 0<y:=radial_radius_pos K hc θ
  change (∫ q,((x-y)/t)*(y+(x-y)*q)^(dim-1)*F ((y+(x-y)*q)•θ.val) ∂(volume.restrict (Ioo 0 1)))=
      ((∫ r in Ioo (0:ℝ) x,r^(dim-1)*F (r•θ.val))-(∫ r in Ioo (0:ℝ) y,r^(dim-1)*F (r•θ.val)))/t
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have Hshell := affine_shell_integral y x hxy (fun r=>r^(dim-1)*F (r•θ.val))
  have he : ((x-y)/t)*(∫ q in Ioo (0:ℝ) 1,(y+(x-y)*q)^(dim-1)*F ((y+(x-y)*q)•θ.val))=(∫ r in Ioo y x,r^(dim-1)*F (r•θ.val))/t := by rw [Hshell]; ring
  rw [he]
  have hcont : Continuous (fun r : ℝ=>r^(dim-1)*F (r•θ.val)) := (continuous_id.pow _).mul (hF.comp (continuous_id.smul continuous_const))
  have hi0 := hcont.intervalIntegrable (μ:=volume) 0 y
  have hi1 := hcont.intervalIntegrable (μ:=volume) y x
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hxy,
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hx.le,
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hy.le,
    ←intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
  ring
#print axioms weighted_wall_volume_derivative
end RobinFull
