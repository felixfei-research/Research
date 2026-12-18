import WassersteinStreamLocal

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology ContDiff
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 3500000

theorem stream_rect_y (P D : ℝ→ℝ→ℝ) (f g : ℝ→ℝ) (a b c d : ℝ)
    (hcd : c≤d) (hf : ContDiff ℝ 1 f) (hfc : f c=0) (hfd : f d=0)
    (hSections : ∀ x∈Ioc a b, ContinuousOn (P x) (Icc c d) ∧ ContinuousOn (D x) (Icc c d) ∧
      ∀ y∈Icc c d, HasDerivAt (P x) (D x y) y)
    (hA : Integrable (fun z : ℝ×ℝ => -P z.1 z.2 * g z.1 * deriv f z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hD : Integrable (fun z : ℝ×ℝ => D z.1 z.2*g z.1*f z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    (∫ z : ℝ×ℝ, -P z.1 z.2 * g z.1 * deriv f z.2 ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) =
    ∫ z : ℝ×ℝ, D z.1 z.2*g z.1*f z.2 ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [integral_prod _ hA, integral_prod _ hD]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  obtain ⟨hP,hD,hDer⟩ := hSections x hx
  exact integrate_stream_y (P x) (D x) f (g x) c d hcd hP hD hDer hf hfc hfd

theorem stream_rect_x (P D : ℝ→ℝ→ℝ) (f g : ℝ→ℝ) (a b c d : ℝ)
    (hab : a≤b) (hg : ContDiff ℝ 1 g) (hga : g a=0) (hgb : g b=0)
    (hSections : ∀ y∈Ioc c d, ContinuousOn (fun x => P x y) (Icc a b) ∧
      ContinuousOn (fun x => D x y) (Icc a b) ∧ ∀ x∈Icc a b,
        HasDerivAt (fun t => P t y) (D x y) x)
    (hA : Integrable (fun z : ℝ×ℝ => P z.1 z.2 * deriv g z.1 * f z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hD : Integrable (fun z : ℝ×ℝ => -D z.1 z.2*g z.1*f z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    (∫ z : ℝ×ℝ, P z.1 z.2 * deriv g z.1 * f z.2 ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) =
    ∫ z : ℝ×ℝ, -D z.1 z.2*g z.1*f z.2 ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [integral_prod_symm _ hA, integral_prod_symm _ hD]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  obtain ⟨hP,hD,hDer⟩ := hSections y hy
  exact integrate_stream_x (fun x => P x y) (fun x => D x y) g (f y) a b hab hP hD hDer hg hga hgb

theorem rectangle_section_right (P : ℝ×ℝ → ℝ) (a b c d x : ℝ)
    (hP : ContinuousOn P (Icc a b ×ˢ Icc c d)) (hx : x∈Icc a b) :
    ContinuousOn (fun y => P (x,y)) (Icc c d) :=
  hP.comp (continuous_const.prodMk (continuous_id : Continuous (id : ℝ→ℝ))).continuousOn
    (fun _ hy => ⟨hx,hy⟩)

theorem rectangle_section_left (P : ℝ×ℝ → ℝ) (a b c d y : ℝ)
    (hP : ContinuousOn P (Icc a b ×ˢ Icc c d)) (hy : y∈Icc c d) :
    ContinuousOn (fun x => P (x,y)) (Icc a b) :=
  hP.comp ((continuous_id : Continuous (id : ℝ→ℝ)).prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx,hy⟩)

theorem strict_score_on_rectangle (p δ a b c d u v : ℝ) (f g : ℝ→ℝ)
    (hδ : 0<δ) (hu : u∈Ioo a b) (hv : v∈Ioo c d)
    (fC : ContDiff ℝ 1 f) (gC : ContDiff ℝ 1 g) (F' : Continuous (deriv f)) (G' : Continuous (deriv g))
    (f0 : ∀ y∉Ioo c d, f y=0) (g0 : ∀ x∉Ioo a b, g x=0)
    (fd0 : ∀ y∉Ioo c d, deriv f y=0) (gd0 : ∀ x∉Ioo a b, deriv g x=0)
    (fn : ∀ y, 0≤f y) (gn : ∀ x, 0≤g x) (fu : f v=1) (gu : g u=1)
    (hbox : (Icc a b ×ˢ Icc c d) ⊆ (Ioo δ (1-δ) ×ˢ Ioo δ (1-δ)))
    (hp : ∀ z ∈ Icc a b ×ˢ Icc c d,
      0<normQ (gaussInverse z.1) (gaussInverse z.2) ∧ 0<pulledCurl p z.1 z.2) :
    (∫ z, streamScore p f g z ∂uniform2)<0 := by
  let BX := Icc a b; let BY := Icc c d
  let X := Ioc a b; let Y := Ioc c d
  let B := BX ×ˢ BY
  let ν := (volume : Measure ℝ).restrict X |>.prod (volume.restrict Y)
  have hab : a≤b := hu.1.le.trans hu.2.le
  have hcd : c≤d := hv.1.le.trans hv.2.le
  have hFields (z) (hz : z∈B) :=
    pulled_fields_continuousAt p z.1 z.2
      (show z.1 ∈ Ioo 0 1 from ⟨hδ.trans (hbox hz).1.1, (hbox hz).1.2.trans (by linarith)⟩)
      (show z.2 ∈ Ioo 0 1 from ⟨hδ.trans (hbox hz).2.1, (hbox hz).2.2.trans (by linarith)⟩)
      (hp z hz).1
  have CX : ContinuousOn (fun z : ℝ×ℝ => pulledCovectorX p z.1 z.2) B := fun z hz => (hFields z hz).1.continuousWithinAt
  have CY : ContinuousOn (fun z : ℝ×ℝ => pulledCovectorY p z.1 z.2) B := fun z hz => (hFields z hz).2.1.continuousWithinAt
  have DX : ContinuousOn (fun z : ℝ×ℝ => crossX p z.1 z.2) B := fun z hz => (hFields z hz).2.2.1.continuousWithinAt
  have DY : ContinuousOn (fun z : ℝ×ℝ => crossY p z.1 z.2) B := fun z hz => (hFields z hz).2.2.2.continuousWithinAt
  let A (z : ℝ×ℝ) := -pulledCovectorX p z.1 z.2 * g z.1 * deriv f z.2
  let Z (z : ℝ×ℝ) := pulledCovectorY p z.1 z.2 * deriv g z.1 * f z.2
  let A' (z : ℝ×ℝ) := crossY p z.1 z.2 * g z.1 * f z.2
  let Z' (z : ℝ×ℝ) := -crossX p z.1 z.2 * g z.1 * f z.2
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsub : X ×ˢ Y ⊆ B := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have Int (h : ℝ×ℝ → ℝ) (hc₀ : ContinuousOn h B) : Integrable h ν := by
    dsimp [ν]
    rw [Measure.prod_restrict]
    exact (hc₀.integrableOn_compact hB).mono_set hsub
  have ig : ContinuousOn (fun z : ℝ×ℝ => g z.1) B := (gC.continuous.comp continuous_fst).continuousOn
  have ifn : ContinuousOn (fun z : ℝ×ℝ => f z.2) B := (fC.continuous.comp continuous_snd).continuousOn
  have IA := Int A ((CX.neg.mul ig).mul (F'.comp continuous_snd).continuousOn)
  have IZ := Int Z ((CY.mul (G'.comp continuous_fst).continuousOn).mul ifn)
  have IAp := Int A' ((DY.mul ig).mul ifn)
  have IZp := Int Z' ((DX.neg.mul ig).mul ifn)
  have hbox' : X ×ˢ Y ⊆ interiorSquare := by
    intro z hz
    have h := hbox (hsub hz)
    exact ⟨⟨hδ.trans h.1.1,h.1.2.trans (by linarith)⟩,⟨hδ.trans h.2.1,h.2.2.trans (by linarith)⟩⟩
  have hcut : (∫ z, streamScore p f g z ∂uniform2) = ∫ z, streamScore p f g z ∂ν := by
    have hh : ∀ z ∉ X ×ˢ Y, streamScore p f g z = 0 := by
      rintro ⟨x,y⟩ hz
      by_cases hx : x∈X
      · have hy : y∉Y := fun h => hz ⟨hx,h⟩
        have hy' : y∉Ioo c d := fun h => hy ⟨h.1,h.2.le⟩
        simp [streamScore,f0 y hy',fd0 y hy']
      · have hx' : x∉Ioo a b := fun h => hx ⟨h.1,h.2.le⟩
        simp [streamScore,g0 x hx',gd0 x hx']
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh]
    unfold uniform2 unif01
    dsimp [ν]
    rw [Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioc),
      Set.inter_eq_left.mpr (show Ioc a b ×ˢ Ioc c d ⊆ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 from hbox')]
  have hpY (x : ℝ) (hx : x∈X) : ∀ y∈Icc c d, y∈Ioo (0:ℝ) 1 ∧ 0<normQ (gaussInverse x) (gaussInverse y) := by
    intro y hy
    have H := hbox (show (x,y)∈B from ⟨Ioc_subset_Icc_self hx,hy⟩)
    have H₂ : y ∈ Ioo δ (1-δ) := H.2
    exact ⟨⟨by linarith [H₂.1],by linarith [H₂.2]⟩,(hp (x,y) ⟨Ioc_subset_Icc_self hx,hy⟩).1⟩
  have hpX (y : ℝ) (hy : y∈Y) : ∀ x∈Icc a b, x∈Ioo (0:ℝ) 1 ∧ 0<normQ (gaussInverse x) (gaussInverse y) := by
    intro x hx
    have H := hbox (show (x,y)∈B from ⟨hx,Ioc_subset_Icc_self hy⟩)
    have H₁ : x ∈ Ioo δ (1-δ) := H.1
    exact ⟨⟨by linarith [H₁.1],by linarith [H₁.2]⟩,(hp (x,y) ⟨hx,Ioc_subset_Icc_self hy⟩).1⟩
  have hAy : ∀ x∈X, ContinuousOn (pulledCovectorX p x) (Icc c d) ∧
      ContinuousOn (crossY p x) (Icc c d) ∧ ∀ y∈Icc c d, HasDerivAt (pulledCovectorX p x) (crossY p x y) y := by
    intro x hx
    refine ⟨rectangle_section_right (fun z => pulledCovectorX p z.1 z.2) a b c d x CX
        (Ioc_subset_Icc_self hx),
      rectangle_section_right (fun z => crossY p z.1 z.2) a b c d x DY (Ioc_subset_Icc_self hx), ?_⟩
    intro y hy
    exact pulledCrossY p x y (hpY x hx y hy).1 (hpY x hx y hy).2
  have hAx : ∀ y∈Y, ContinuousOn (fun x => pulledCovectorY p x y) (Icc a b) ∧
      ContinuousOn (fun x => crossX p x y) (Icc a b) ∧ ∀ x∈Icc a b,
        HasDerivAt (fun t => pulledCovectorY p t y) (crossX p x y) x := by
    intro y hy
    refine ⟨rectangle_section_left (fun z => pulledCovectorY p z.1 z.2) a b c d y CY
        (Ioc_subset_Icc_self hy),
      rectangle_section_left (fun z => crossX p z.1 z.2) a b c d y DX (Ioc_subset_Icc_self hy), ?_⟩
    intro x hx
    exact pulledCrossX p x y (hpX y hy x hx).1 (hpX y hy x hx).2
  have hA := stream_rect_y (pulledCovectorX p) (crossY p) f g a b c d hcd fC
    (f0 c (by simp)) (f0 d (by simp)) hAy IA IAp
  have hZ := stream_rect_x (pulledCovectorY p) (crossX p) f g a b c d hab gC
    (g0 a (by simp)) (g0 b (by simp)) hAx IZ IZp
  rw [hcut]
  change (∫ z, A z+Z z ∂ν)<0
  rw [integral_add IA IZ]
  have hhA : (∫ z,A z ∂ν) = ∫ z,A' z ∂ν := hA
  have hhZ : (∫ z,Z z ∂ν) = ∫ z,Z' z ∂ν := hZ
  rw [hhA,hhZ,← integral_add IAp IZp]
  have he (z : ℝ×ℝ) : A' z+Z' z = -(pulledCurl p z.1 z.2 * g z.1 * f z.2) := by
    rw [curl_eq_cross_sub]; unfold A' Z'; ring
  simp_rw [he,integral_neg]
  apply neg_neg_of_pos
  let j (z : ℝ×ℝ) := pulledCurl p z.1 z.2 * g z.1 * f z.2
  have ji : Integrable j ν := by
    have h := (IAp.add IZp).neg
    have hEq : -(A' + Z') = j := by
      funext z
      simp only [Pi.neg_apply,Pi.add_apply,he,neg_neg,j]
    rwa [hEq] at h
  have hnon : 0 ≤ᵐ[ν] j := by
    have hBae : ∀ᵐ z ∂ν, z ∈ X ×ˢ Y := by
      dsimp [ν]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hBae] with z hz
    exact mul_nonneg (mul_nonneg (hp z (hsub hz)).2.le (gn _)) (fn _)
  rw [integral_pos_iff_support_of_nonneg_ae hnon ji]
  have hUV : (u,v)∈B := ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩
  have hUV' := hbox hUV
  have hU : u∈Ioo (0:ℝ) 1 := by exact ⟨by linarith [hUV'.1.1],by linarith [hUV'.1.2]⟩
  have hV : v∈Ioo (0:ℝ) 1 := by exact ⟨by linarith [hUV'.2.1],by linarith [hUV'.2.2]⟩
  have hC : ContinuousAt j (u,v) :=
    ((continuousAt_pulledCurl p u v hU hV (hp _ hUV).1).mul
      ((gC.continuous.comp continuous_fst).continuousAt)).mul ((fC.continuous.comp continuous_snd).continuousAt)
  have hjpos : 0<j (u,v) := by
    dsimp [j]
    rw [gu,fu,mul_one,mul_one]
    exact (hp _ hUV).2
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hC.tendsto.eventually (Ioi_mem_nhds hjpos))
  let w := min (min (min (u-a) (b-u)) (min (v-c) (d-v))) (ε/2)
  have hw : 0<w := lt_min (lt_min (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
    (lt_min (by linarith [hv.1]) (by linarith [hv.2]))) (by positivity)
  have hwu : w≤u-a := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have huw : w≤b-u := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwv : w≤v-c := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvw : w≤d-v := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub' : Ioo (u-w) (u+w) ×ˢ Ioo (v-w) (v+w) ⊆ Function.support j := by
    intro z ⟨hx,hy⟩
    have hz : z ∈ Metric.ball (u,v) ε := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · change dist z.1 u < ε
        rw [Real.dist_eq,abs_lt]
        have hwe : w ≤ ε/2 := min_le_right _ _
        exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      · change dist z.2 v < ε
        rw [Real.dist_eq,abs_lt]
        have hwe : w ≤ ε/2 := min_le_right _ _
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (show 0<j z from hball hz).ne' 
  refine lt_of_lt_of_le ?_ (measure_mono hsub')
  dsimp [ν]
  rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioo,Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr, Set.inter_eq_left.mpr,Real.volume_Ioo,Real.volume_Ioo]
  · exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · intro z z0
    exact ⟨by linarith [z0.1],by linarith [z0.2]⟩
  · intro z z0
    exact ⟨by linarith [z0.1],by linarith [z0.2]⟩

theorem strict_score_on_box (p r δ : ℝ) (hr : 0<r) (hδ : 0<δ)
    (hbox : (Icc (localX-r) (localX+r) ×ˢ Icc (localY-r) (localY+r)) ⊆
      (Ioo δ (1-δ) ×ˢ Ioo δ (1-δ)))
    (hp : ∀ z ∈ Icc (localX-r) (localX+r) ×ˢ Icc (localY-r) (localY+r),
      0<normQ (gaussInverse z.1) (gaussInverse z.2) ∧ 0<pulledCurl p z.1 z.2) :
    (∫ z, streamScore p (localBump localY r hr) (localBump localX r hr) z ∂uniform2) < 0 := by
  let F := localBump localY r hr
  let G := localBump localX r hr
  exact strict_score_on_rectangle p δ _ _ _ _ localX localY F G hδ
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ F.contDiff G.contDiff
    (bump_continuousDeriv F) (bump_continuousDeriv G)
    (fun _ h => bump_zero_outside _ _ _ h) (fun _ h => bump_zero_outside _ _ _ h)
    (fun _ h => bump_deriv_zero_outside _ _ _ h) (fun _ h => bump_deriv_zero_outside _ _ _ h)
    (fun _ => F.nonneg) (fun _ => G.nonneg) (bump_one_center _ _ _) (bump_one_center _ _ _) hbox hp

end HermiteGap
