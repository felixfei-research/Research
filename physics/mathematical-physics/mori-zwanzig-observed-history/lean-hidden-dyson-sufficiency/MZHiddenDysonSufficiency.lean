import MZRawRangeSufficiency
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZDysonSuff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem graph_orbit (A : H →ₗ.[ℂ] H) (S : ℝ → H →L[ℂ] H)
    (hS : MZRawDyson.SemigroupOnPositive S) (hG : MZRawDyson.GeneratedBy A S)
    {x y : H} (hxy : (x,y) ∈ A.graph) {t : ℝ} (ht : 0 ≤ t) :
    (S t x,S t y) ∈ A.graph := by
  have h := (hG x y).mp hxy
  have hh := ((S t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt (0:ℝ) h
  apply (hG _ _).mpr
  apply hh.congr
  · intro s hs
    change S s (S t x) = S t (S s x)
    rw [hS.2.2 s hs t ht x,hS.2.2 t ht s hs x,add_comm]
  · change S 0 (S t x) = S t (S 0 x)
    rw [hS.2.1,hS.2.1]

def graphSourcePair (K : Submodule ℂ H) [K.HasOrthogonalProjection] (L : H →ₗ.[ℂ] H)
    (p : (MZYosida.rawCompression K L).graph) : L.graph :=
  let u := Classical.choose ((MZYosida.rawCompression K L).mem_graph_iff.mp p.2)
  have hu := Classical.choose_spec ((MZYosida.rawCompression K L).mem_graph_iff.mp p.2)
  let v : L.domain := ⟨(u.1:H),u.2⟩
  ⟨((p.1.1:H),L v),L.mem_graph_iff.mpr ⟨v,congrArg (fun a : K => (a:H)) hu.1,rfl⟩⟩

def graphSource (K : Submodule ℂ H) [K.HasOrthogonalProjection] (L : H →ₗ.[ℂ] H) :
    (MZYosida.rawCompression K L).graph →ₗ[ℂ] L.graph where
  toFun := graphSourcePair K L
  map_add' := by
    intro p q
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact MZRawDyson.graph_is_functional L
        (graphSourcePair K L (p+q)).2 ((graphSourcePair K L p + graphSourcePair K L q).2)
  map_smul' := by
    intro c p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact MZRawDyson.graph_is_functional L
        (graphSourcePair K L (c • p)).2 ((c • graphSourcePair K L p).2)

theorem graphSource_continuous (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (hK : IsClosed (K : Set H)) (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hA : (MZYosida.rawCompression K L).IsClosed) :
    Continuous (graphSource K L) := by
  letI : CompleteSpace K := hK.completeSpace_coe
  letI : CompleteSpace (MZYosida.rawCompression K L).graph := hA.completeSpace_coe
  letI : CompleteSpace L.graph := hL.completeSpace_coe
  apply LinearMap.continuous_of_isClosed_graph
  let F : (MZYosida.rawCompression K L).graph × L.graph → H × H :=
    fun z => ((z.1.1.1:H),z.2.1.1)
  have hF : Continuous F := by fun_prop
  have he : ((graphSource K L).graph : Set _) = {z | (F z).1 = (F z).2} := by
    ext z
    change z.2 = graphSource K L z.1 ↔ _
    constructor
    · intro hz
      change (z.1.1.1:H) = z.2.1.1
      rw [hz]
      rfl
    · intro hz
      change (z.1.1.1:H) = z.2.1.1 at hz
      apply Subtype.ext
      apply Prod.ext
      · exact hz.symm
      · apply MZRawDyson.graph_is_functional L
        · exact z.2.2
        · rw [← hz]
          exact (graphSource K L z.1).2
  rw [he]
  exact isClosed_eq hF.fst hF.snd
theorem domain_orbit_continuous_graph
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hA : (MZYosida.rawCompression K L).IsClosed)
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S)
    (x : (MZYosida.rawCompression K L).domain) :
    ∃ g : ℝ → H, ContinuousOn g (Ici 0) ∧
      ∀ t ≥ 0, ((S t x.1:H),g t) ∈ L.graph ∧
        K.starProjection (g t) = (S t (MZYosida.rawCompression K L x):H) := by
  letI : CompleteSpace K := hK.completeSpace_coe
  let A := MZYosida.rawCompression K L
  have hx : (x.1,A x) ∈ A.graph := A.mem_graph_iff.mpr ⟨x,rfl,rfl⟩
  let p : ℝ → A.graph := fun t =>
    ⟨(S (max t 0) x.1, S (max t 0) (A x)),graph_orbit A S hS hG hx (le_max_right _ _)⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    exact ((hS.1 x.1).comp_continuous (continuous_id.max continuous_const)
      (fun z => show max z 0 ∈ Ici (0:ℝ) from le_max_right z (0:ℝ))).prodMk
      ((hS.1 (A x)).comp_continuous (continuous_id.max continuous_const)
      (fun z => show max z 0 ∈ Ici (0:ℝ) from le_max_right z (0:ℝ)))
  let g : ℝ → H := fun t => (graphSource K L (p t)).1.2
  refine ⟨g,?_,?_⟩
  · exact (continuous_snd.comp (continuous_subtype_val.comp
      ((graphSource_continuous K hK L hL hA).comp hp))).continuousOn
  · intro t ht
    have hgp := (graphSource K L (p t)).2
    change ((S (max t 0) x.1:H),g t) ∈ L.graph at hgp
    rw [max_eq_left ht] at hgp
    refine ⟨hgp,?_⟩
    have hpg := (A.mem_graph_iff.mp (p t).2)
    obtain ⟨u,hu,hv⟩ := hpg
    let v : L.domain := ⟨(u.1:H),u.2⟩
    have hvg : ((S t x.1:H),L v) ∈ L.graph := by
      refine L.mem_graph_iff.mpr ⟨v,?_,rfl⟩
      change (u.1:H) = (S t x.1:H)
      change u.1 = S (max t 0) x.1 at hu
      rw [hu,max_eq_left ht]
    have hEq := MZRawDyson.graph_is_functional L hgp hvg
    rw [hEq]
    change (A u : H) = _
    change A u = S (max t 0) (A x) at hv
    rw [hv,max_eq_left ht]

theorem graph_orbit_integrated
    (A : H →ₗ.[ℂ] H) (hA : A.IsClosed) (S : ℝ → H →L[ℂ] H)
    (hS : MZRawDyson.SemigroupOnPositive S) (hG : MZRawDyson.GeneratedBy A S)
    (x : A.domain) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, S s (A x)) = S t x.1 - x.1 := by
  rcases eq_or_lt_of_le ht with he|hp
  · rw [← he,hS.2.1,sub_self,intervalIntegral.integral_same]
  have hi y : IntegrableOn (fun s => S s y) (Ioc (0:ℝ) t) :=
    (((hS.1 y).mono (show Icc 0 t ⊆ Ici 0 from fun _ hz => hz.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact MZRawDyson.graph_is_functional A
    (MZRawDyson.graph_interval_integral A.graph hA hp _ _ (hi x.1) (hi (A x)) <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        graph_orbit A S hS hG (A.mem_graph_iff.mpr ⟨x,rfl,rfl⟩) hs.1.le)
    (MZRawDyson.ambient_primitive_graph A S hS hG x.1 ht)
theorem forcing_continuous (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (h : ℝ → H) (hh : IntegrableOn h (Ioc 0 T)) :
    ContinuousOn (MZRawDyson.forcingU U h) (Icc 0 T) := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let V := fun t s : ℝ => U (MZRawDyson.cutTime T (t-s)) (h s)
  let F := fun t : ℝ => (Iic t).indicator (V t)
  have hcont := MZRawDyson.joint_clamped U hU hT hC hb
  have hv (t : ℝ) : AEStronglyMeasurable (V t) μ :=
    hcont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ := (hv t).indicator measurableSet_Iic
  have hBd (t s : ℝ) : ‖F t s‖ ≤ C * ‖h s‖ := by
    by_cases hs : s ≤ t
    · rw [show F t s = V t s from indicator_of_mem (show s ∈ Iic t from hs) (V t)]
      exact hb _ ⟨le_min hT (le_max_right _ _),min_le_left _ _⟩ _
    · rw [show F t s = 0 from indicator_of_notMem (show s ∉ Iic t from hs) (V t),norm_zero]
      positivity
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) :
      MZRawDyson.forcingU U h t = ∫ s, F t s ∂μ := by
    rw [MZRawDyson.forcingU,intervalIntegral.integral_of_le ht.1]
    unfold F μ
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    have hEq : Iic t ∩ Ioc (0:ℝ) T = Ioc 0 t := by
      ext r
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h2.1,h1⟩
      · intro hr
        exact ⟨hr.2,hr.1,hr.2.trans ht.2⟩
    rw [hEq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change U (t-s) (h s) = U (MZRawDyson.cutTime T (t-s)) (h s)
    rw [MZRawDyson.cutTime,max_eq_left (sub_nonneg.mpr hs.2),min_eq_right (by linarith [hs.1,ht.2])]
  apply ContinuousOn.congr _ hJ
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun s => C * ‖h s‖)
    (Eventually.of_forall hm) (Eventually.of_forall fun n => Eventually.of_forall (hBd n))
    (hh.norm.const_mul C)
  have hne : ∀ᵐ s ∂μ, s ≠ t := by
    have hv' : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      rw [ae_iff]
      simp
    exact ae_mono Measure.restrict_le_self hv'
  filter_upwards [hne] with s hs
  have hc : Continuous (fun a : ℝ => V a s) := hcont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  rcases lt_or_gt_of_ne hs with hst|hts
  · have he : ∀ᶠ a in 𝓝[Icc (0:ℝ) T] t, s < a :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)
    have hF : F t s = V t s := indicator_of_mem (show s ∈ Iic t from hst.le) (V t)
    rw [hF]
    exact hc.continuousAt.continuousWithinAt.congr' (he.mono fun a ha => (indicator_of_mem (show s ∈ Iic a from ha.le) (V a)).symm)
  · have he : ∀ᶠ a in 𝓝[Icc (0:ℝ) T] t, a < s :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)
    have hF : F t s = 0 := indicator_of_notMem (show s ∉ Iic t from hts.not_ge) (V t)
    rw [hF]
    exact tendsto_const_nhds.congr' (he.mono fun a ha => (indicator_of_notMem (show s ∉ Iic a from ha.not_ge) (V a)).symm)
theorem integrated_equal (L : H →ₗ.[ℂ] H) {T ω : ℝ}
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ ω * ‖(x:H)‖^2)
    (w r h : ℝ → H) (hw : ContinuousOn w (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (x : H)
    (hg : ∀ t ∈ Icc 0 T, (MZRaw.prim w t,w t - x + MZRaw.prim h t) ∈ L.graph)
    (hg' : ∀ t ∈ Icc 0 T, (MZRaw.prim r t,r t - x + MZRaw.prim h t) ∈ L.graph) :
    ∀ t ∈ Icc (0:ℝ) T, w t = r t := by
  intro t ht
  let c := MZRawDyson.cutTime T
  have hc : Continuous c := continuous_const.min (continuous_id.max continuous_const)
  have hcm (a : ℝ) : c a ∈ Icc 0 T :=
    ⟨le_min (ht.1.trans ht.2) (le_max_right _ _), min_le_left _ _⟩
  have hid (a : ℝ) (ha : a ∈ Icc 0 T) : c a = a := by
    change min T (max a 0) = a
    rw [max_eq_left ha.1,min_eq_right ha.2]
  let f := fun s => w (c s) - r (c s)
  have hf : Continuous f := (hw.comp_continuous hc hcm).sub (hr.comp_continuous hc hcm)
  let z := MZRaw.prim f
  have hzcont : Continuous z := continuous_iff_continuousAt.mpr fun s => (MZRaw.prim_der hf s).continuousAt
  have hzg (s : ℝ) (hs : s ∈ Icc 0 T) : (z s, f s) ∈ L.graph := by
    have hs₀ : z s = MZRaw.prim w s - MZRaw.prim r s := by
      change (∫ a in (0:ℝ)..s, f a) = _
      calc
        _ = ∫ a in (0:ℝ)..s, (w a - r a) := by
          apply intervalIntegral.integral_congr
          intro a ha
          rw [uIcc_of_le hs.1] at ha
          change w (c a) - r (c a) = w a - r a
          rw [hid a ⟨ha.1,ha.2.trans hs.2⟩]
        _ = _ := intervalIntegral.integral_sub
          ((hw.mono (show Icc 0 s ⊆ Icc 0 T from fun _ ha => ⟨ha.1,ha.2.trans hs.2⟩)).intervalIntegrable_of_Icc hs.1)
          ((hr.mono (show Icc 0 s ⊆ Icc 0 T from fun _ ha => ⟨ha.1,ha.2.trans hs.2⟩)).intervalIntegrable_of_Icc hs.1)
    have hh := L.graph.sub_mem (hg s hs) (hg' s hs)
    rw [hs₀,show f s = (w s - x + MZRaw.prim h s) - (r s - x + MZRaw.prim h s) by
      dsimp [f]; rw [hid s hs]; abel]
    exact hh
  have hzz (s : ℝ) (hs : s ∈ Icc 0 T) : z s = 0 := by
    have hdiss : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2 := by
      intro a b hab
      obtain ⟨u,hu,hv⟩ := L.mem_graph_iff.mp hab
      simpa [hu,hv] using hd u
    have he := MZRaw.norm_energy (⊤ : Submodule ℂ H) L.graph hdiss z
      (a := 0) (b := s) hzcont.continuousOn
      (fun _ _ => Submodule.mem_top) (fun a ha => ⟨f a,hzg a ⟨ha.1.le,ha.2.le.trans hs.2⟩,by
        simpa [z,Submodule.starProjection_top] using MZRaw.prim_der hf a⟩) hs.1
    have hzero : z 0 = 0 := intervalIntegral.integral_same
    rw [hzero,norm_zero,mul_zero,norm_le_zero_iff] at he
    exact he
  have hzero : (z t, (0:H)) ∈ L.graph := by rw [hzz t ht]; exact L.graph.zero_mem
  have hft := MZRawDyson.graph_is_functional L (hzg t ht) hzero
  change w (c t) - r (c t) = 0 at hft
  rw [hid t ht] at hft
  exact sub_eq_zero.mp hft
theorem domain_dyson
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (hA : (MZYosida.rawCompression K L).IsClosed)
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U) (hGU : MZRawDyson.GeneratedBy L U)
    {T C ω : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ ω * ‖(x:H)‖^2)
    (x : (MZYosida.rawCompression K L).domain) :
    ∃ h : ℝ → H, ContinuousOn h (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ((S t x.1 : H),h t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
      ∀ t ∈ Icc 0 T, (S t x.1 : H) = U t (x.1:H) - MZRawDyson.forcingU U h t := by
  letI : CompleteSpace K := hK.completeSpace_coe
  let A := MZYosida.rawCompression K L
  obtain ⟨g,hgc,hg⟩ := domain_orbit_continuous_graph K hK L hL hA S hS hG x
  let w : ℝ → H := fun t => (S t x.1:H)
  let v : ℝ → H := fun t => (S t (A x):H)
  let h : ℝ → H := fun t => g t - v t
  have hc (y : K) : ContinuousOn (fun t => (S t y:H)) (Ici 0) :=
    continuous_subtype_val.comp_continuousOn (hS.1 y)
  have hw := hc x.1
  have hv := hc (A x)
  have hh := hgc.sub hv
  have hsub (t : ℝ) (ht : 0 ≤ t) : Icc 0 t ⊆ Ici 0 := fun _ hs => hs.1
  have hin {f : ℝ → H} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
      IntervalIntegrable f volume 0 t := (hf.mono (hsub t ht)).intervalIntegrable_of_Icc ht
  have hhi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hin hh hT.le)
  refine ⟨h,hh.mono (hsub T hT.le),?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,hug⟩ := L.mem_graph_iff.mp (hg t ht.1).1
    refine (MZRawDyson.observedOperator K L).mem_graph_iff.mpr ⟨⟨u.1,u.2⟩,hu,?_⟩
    change L u - K.starProjection (L u) = g t-v t
    rw [hug,(hg t ht.1).2]
  · let r := fun t => U t (x.1:H) - MZRawDyson.forcingU U h t
    have hrc : ContinuousOn r (Icc 0 T) :=
      ((hU.1 _).mono (hsub T hT.le)).sub (forcing_continuous U hU hT.le hC hb h hhi)
    apply integrated_equal L hd w r h (hw.mono (hsub T hT.le)) hrc (x.1:H) ?_
      (MZRawDyson.dyson_integrated_graph L hL U hU hGU hT hC hb (x.1:H) r h hhi (fun _ _ => rfl))
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he|hp
    · rw [← he]
      simp only [MZRaw.prim,intervalIntegral.integral_same,add_zero,w,hS.2.1,sub_self]
      exact L.graph.zero_mem
    · have hInt := MZRawDyson.graph_interval_integral L.graph hL hp w g
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hin hw ht.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hin hgc ht.1))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hg s hs.1.le).1)
      have hIV : (∫ s in (0:ℝ)..t, v s) = w t - (x.1:H) := by
        change (∫ s in (0:ℝ)..t, K.subtypeL (S s (A x))) = _
        rw [K.subtypeL.intervalIntegral_comp_comm (((hS.1 (A x)).mono
          (hsub t ht.1)).intervalIntegrable_of_Icc ht.1),graph_orbit_integrated A hA S hS hG x ht.1]
        rfl
      change ((∫ s in (0:ℝ)..t,w s),w t - (x.1:H) + ∫ s in (0:ℝ)..t, h s) ∈ L.graph
      rw [← hIV,show (∫ s in (0:ℝ)..t, h s) = (∫ s in (0:ℝ)..t, g s) -
        (∫ s in (0:ℝ)..t, v s) from intervalIntegral.integral_sub (hin hgc ht.1) (hin hv ht.1)]
      convert hInt using 2 <;> abel
theorem forcing_norm_bound
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (h : ℝ → H) (hh : IntegrableOn h (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖MZRawDyson.forcingU U h t‖ ≤ C * ∫ s in Ioc (0:ℝ) T, ‖h s‖ := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let V := fun s : ℝ => U (MZRawDyson.cutTime T (t-s)) (h s)
  let F := (Iic t).indicator V
  have hm : AEStronglyMeasurable F μ :=
    ((MZRawDyson.joint_clamped U hU hT hC hb).comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hh.aestronglyMeasurable)).indicator measurableSet_Iic
  have hFd (s : ℝ) : ‖F s‖ ≤ C * ‖h s‖ := by
    by_cases hs : s ≤ t
    · rw [show F s = V s from indicator_of_mem (show s ∈ Iic t from hs) V]
      exact hb _ ⟨le_min hT (le_max_right _ _),min_le_left _ _⟩ _
    · rw [show F s = 0 from indicator_of_notMem (show s ∉ Iic t from hs) V,norm_zero]
      positivity
  have hBd : Integrable (fun s => C * ‖h s‖) μ := hh.norm.const_mul C
  have hiF := hBd.mono' hm (Eventually.of_forall hFd)
  have hJ : MZRawDyson.forcingU U h t = ∫ s, F s ∂μ := by
    rw [MZRawDyson.forcingU,intervalIntegral.integral_of_le ht.1]
    unfold F μ
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    have hEq : Iic t ∩ Ioc (0:ℝ) T = Ioc 0 t := by
      ext r
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h2.1,h1⟩
      · intro hr
        exact ⟨hr.2,hr.1,hr.2.trans ht.2⟩
    rw [hEq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change U (t-s) (h s) = U (MZRawDyson.cutTime T (t-s)) (h s)
    rw [MZRawDyson.cutTime,max_eq_left (sub_nonneg.mpr hs.2),min_eq_right (by linarith [hs.1,ht.2])]
  rw [hJ,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hiF.norm hBd hFd)
theorem forcing_sub
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    {f g : ℝ → H} (hf : IntegrableOn f (Ioc 0 T)) (hg : IntegrableOn g (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MZRawDyson.forcingU U (f-g) t = MZRawDyson.forcingU U f t - MZRawDyson.forcingU U g t := by
  have hi {k : ℝ → H} (hk : IntegrableOn k (Ioc 0 T)) :
      IntervalIntegrable (fun s => U (t-s) (k s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    let μ := volume.restrict (Ioc (0:ℝ) t)
    have hh : Integrable k μ := hk.mono_set (fun s hs => ⟨hs.1,hs.2.trans ht.2⟩)
    have hm : AEStronglyMeasurable (fun s => U (MZRawDyson.cutTime T (t-s)) (k s)) μ :=
      (MZRawDyson.joint_clamped U hU hT hC hb).comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
    apply ((hh.norm.const_mul C).mono' hm (Eventually.of_forall fun s =>
      hb _ ⟨le_min hT (le_max_right _ _),min_le_left _ _⟩ _)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [MZRawDyson.cutTime,max_eq_left (sub_nonneg.mpr hs.2),min_eq_right (by linarith [hs.1,ht.2])]
  unfold MZRawDyson.forcingU
  simp_rw [Pi.sub_apply,map_sub]
  exact intervalIntegral.integral_sub (hi hf) (hi hg)

theorem forcing_congr
    (U : ℝ → H →L[ℂ] H) {T t : ℝ} (ht : t ∈ Icc 0 T)
    {f g : ℝ → H} (hfg : f =ᵐ[volume.restrict (Ioc 0 T)] g) :
    MZRawDyson.forcingU U f t = MZRawDyson.forcingU U g t := by
  unfold MZRawDyson.forcingU
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  have he : f =ᵐ[volume.restrict (Ioc 0 t)] g :=
    ae_mono (Measure.restrict_mono (show Ioc (0:ℝ) t ⊆ Ioc 0 T from fun s hs => ⟨hs.1,hs.2.trans ht.2⟩) le_rfl) hfg
  exact he.mono fun s hs => congrArg (U (t-s)) hs

theorem domain_output_norm
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (S : ℝ → K →L[ℂ] K)
    {T Cₜ : ℝ} (hT : 0 < T)
    (hadm : ∀ y : (MZYosida.rawCompression K L).domain, ∃ g : ℝ → H,
      IntegrableOn g (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, ((S t y.1:H),g t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
      (∫ t in (0:ℝ)..T, ‖g t‖) ≤ Cₜ * ‖y.1‖)
    (y : (MZYosida.rawCompression K L).domain) (f : ℝ → H) (hf : IntegrableOn f (Ioc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, ((S t y.1:H),f t) ∈ (MZRawDyson.observedOperator K L).graph) :
    ‖hf.toL1 f‖ ≤ Cₜ * ‖y.1‖ := by
  obtain ⟨g,hg,hgg,hgb⟩ := hadm y
  rw [L1.norm_eq_integral_norm]
  have hh : (fun t => ‖hf.toL1 f t‖) =ᵐ[volume.restrict (Ioc 0 T)] (fun t => ‖g t‖) := by
    filter_upwards [hf.coeFn_toL1,ae_restrict_mem measurableSet_Ioc] with t ht htI
    exact congrArg norm (ht.trans (MZRawDyson.graph_is_functional _
      (hfg t (Ioc_subset_Icc_self htI)) (hgg t (Ioc_subset_Icc_self htI))))
  rw [integral_congr_ae hh,← intervalIntegral.integral_of_le hT.le]
  exact hgb
theorem hidden_dyson_of_admissible
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (hA : (MZYosida.rawCompression K L).IsClosed) (hde : Dense ((MZYosida.rawCompression K L).domain : Set K))
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U) (hGU : MZRawDyson.GeneratedBy L U)
    {T C ω Cₜ : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hCₜ : 0 ≤ Cₜ)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ ω * ‖(x:H)‖^2)
    (hadm : ∀ y : (MZYosida.rawCompression K L).domain, ∃ g : ℝ → H,
      IntegrableOn g (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, ((S t y.1:H),g t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
      (∫ t in (0:ℝ)..T, ‖g t‖) ≤ Cₜ * ‖y.1‖)
    (x : K) :
    ∃ M : MZRawDyson.DysonMotion K L U T (x:H), M.w = fun t => (S t x:H) := by
  classical
  let A := MZYosida.rawCompression K L
  let P := MZRawDyson.observedOperator K L
  let μ := volume.restrict (Ioc (0:ℝ) T)
  obtain ⟨v,hv,hvx⟩ := mem_closure_iff_seq_limit.mp (hde x)
  let y : ℕ → A.domain := fun n => ⟨v n,hv n⟩
  choose f hfc hfg hfd using
    fun n : ℕ => domain_dyson K hK L hL hPL hA S hS hG U hU hGU hT hC hb hd (y n)
  have hfi n : Integrable (f n) μ :=
    (hfc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let Y : ℕ → ℝ →₁[μ] H := fun n => (hfi n).toL1 (f n)
  have hbd (m n : ℕ) : ‖Y m - Y n‖ ≤ Cₜ * ‖v m - v n‖ := by
    change ‖(hfi m).toL1 (f m) - (hfi n).toL1 (f n)‖ ≤ _
    rw [← Integrable.toL1_sub]
    exact domain_output_norm K L S hT hadm (y m-y n) (f m-f n) ((hfi m).sub (hfi n))
      (fun t ht => by
        have hh := P.graph.sub_mem (hfg m t ht) (hfg n t ht)
        simpa only [Submodule.coe_sub,map_sub,Pi.sub_apply] using hh)
  have hCy : CauchySeq Y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hvx.cauchySeq (ε/(Cₜ+1))
      (div_pos hε (by linarith))
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hbd m n).trans_lt ?_
    have hd0 := hN m hm n hn
    rw [dist_eq_norm,lt_div_iff₀ (by linarith : 0 < Cₜ+1)] at hd0
    linarith [norm_nonneg (v m-v n)]
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hCy
  have hgi : Integrable g μ := L1.integrable_coeFn g
  let w : ℝ → H := fun t => (S t x:H)
  have hout : ∀ᵐ t ∂μ, (w t,g t) ∈ P.closure.graph := by
    obtain ⟨n,hn,hne⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    have hfY : ∀ᵐ t ∂μ, ∀ m, Y m t = f m t :=
      ae_all_iff.mpr fun m => (hfi m).coeFn_toL1
    filter_upwards [hne,hfY,ae_restrict_mem measurableSet_Ioc] with t ht htY htI
    have h1 : Tendsto (fun i => (S t (v (n i)):H)) atTop (𝓝 (w t)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp ((S t).continuous.continuousAt.tendsto)).comp
        (hvx.comp hn.tendsto_atTop)
    have h2 : Tendsto (fun i => f (n i) t) atTop (𝓝 (g t)) :=
      ht.congr' (Eventually.of_forall fun i => htY (n i))
    apply hPL.closure_isClosed.mem_of_tendsto (h1.prodMk_nhds h2)
    apply Eventually.of_forall
    intro i
    rw [← hPL.graph_closure_eq_closure_graph]
    exact subset_closure (hfg (n i) t (Ioc_subset_Icc_self htI))
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : w t = U t (x:H) - MZRawDyson.forcingU U g t := by
    have hu : Tendsto (fun n => U t (v n:H)) atTop (𝓝 (U t (x:H))) :=
      ((U t).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp hvx
    have hs : Tendsto (fun n => (S t (v n):H)) atTop (𝓝 (w t)) :=
      (continuous_subtype_val.comp (S t).continuous).continuousAt.tendsto.comp hvx
    have hnorm : Tendsto (fun n => ‖Y n - g‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (hg.sub_const g).norm
    have hB (n : ℕ) : ‖MZRawDyson.forcingU U (f n) t - MZRawDyson.forcingU U g t‖ ≤ C * ‖Y n - g‖ := by
      have hnormEq : ‖Y n-g‖ = ∫ s, ‖f n s-g s‖ ∂μ := by
        rw [L1.norm_eq_integral_norm]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (Y n) g,(hfi n).coeFn_toL1] with s h1 h2
        exact congrArg norm (h1.trans (congrArg (· - g s) h2))
      rw [← forcing_sub U hU hT.le hC hb (hfi n) hgi ht,hnormEq]
      exact forcing_norm_bound U hU hT.le hC hb (f n-g) ((hfi n).sub hgi) ht
    have hfLim : Tendsto (fun n => MZRawDyson.forcingU U (f n) t) atTop
        (𝓝 (MZRawDyson.forcingU U g t)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) hB
      simpa using hnorm.const_mul C
    apply tendsto_nhds_unique hs
    exact (hu.sub hfLim).congr' (Eventually.of_forall fun n => (hfd n t ht).symm)
  refine ⟨⟨w,g,?_,hgi,hout,heq⟩,rfl⟩
  exact (continuous_subtype_val.comp_continuousOn (hS.1 x)).mono fun _ hs => hs.1
/-- Theorem 1, (R.2) sufficiency for all hidden initial data. The raw
    semigroup is produced by (R.1); the premise on that semigroup is the
    finite-time L¹ bound for its actual original-domain observed output. -/
theorem theorem1_hidden_dyson_sufficiency
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hGU : MZRawDyson.GeneratedBy L U) {T ω lam : ℝ} (hT : 0 < T) (hl : ω < lam)
    (hUbound : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (ω*t) * ‖x‖)
    (hR : ∀ z : K, ∃ a : L.domain, (a:H) ∈ K ∧
      lam • (a:H) - K.starProjection (L a) = (z:H)) :
    ∃ S : ℝ → K →L[ℂ] K,
      MZRawDyson.SemigroupOnPositive S ∧
      MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S ∧
      (∀ t ≥ 0, ∀ x, ‖S t x‖ ≤ Real.exp (ω*t) * ‖x‖) ∧
      ((∃ Cₜ ≥ (0:ℝ), ∀ y : (MZYosida.rawCompression K L).domain, ∃ g : ℝ → H,
        IntegrableOn g (Ioc 0 T) ∧
        (∀ t ∈ Icc 0 T, ((S t y.1:H),g t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
        (∫ t in (0:ℝ)..T, ‖g t‖) ≤ Cₜ * ‖y.1‖) →
       ∀ x : K, ∃ M : MZRawDyson.DysonMotion K L U T (x:H), M.w = fun t => (S t x:H)) := by
  have hd := MZRawDyson.actual_generator_shift_dissipative L U hU hGU hT hUbound
  obtain ⟨hA,hde,S,hS,hG,hb,-⟩ := MZYosida.theorem1_raw_range_sufficiency K hK L hl hd hR
  refine ⟨S,hS,hG,hb,?_⟩
  rintro ⟨Cₜ,hCₜ,hadm⟩ x
  let C := Real.exp (max ω 0 * T)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) (x : H) : ‖U t x‖ ≤ C * ‖x‖ := by
    refine (hUbound t ht x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg x))
    exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (le_max_right ω 0))
  exact hidden_dyson_of_admissible K hK L hL hPL hA hde S hS hG U hU hGU hT hC hCₜ hBound hd hadm x
end MZDysonSuff








