import MZHiddenDysonSufficiency
import MZAmbientDataNecessity
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZDysonAmbient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem correction_graph (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hA : (MZYosida.rawCompression K L).IsClosed)
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S) (b : L.domain) :
    let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
    let w := fun t => (b:H) + MZRaw.prim (fun s => (S s z:H)) t
    ∃ g : ℝ → H, ContinuousOn g (Ici 0) ∧
    ∀ t ≥ 0, (w t,g t) ∈ L.graph ∧ K.starProjection (g t) = (S t z:H) := by
  dsimp only
  letI : CompleteSpace K := hK.completeSpace_coe
  let A := MZYosida.rawCompression K L
  let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
  let v := fun t => S (max t 0) z
  have hv : Continuous v := (hS.1 z).comp_continuous (continuous_id.max continuous_const)
    (fun s => show 0 ≤ max s 0 from le_max_right s 0)
  have hvEq (t : ℝ) (ht : 0 ≤ t) : MZRaw.prim v t = MZRawDyson.primitiveU S t z := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    change S (max s 0) z = S s z
    rw [max_eq_left hs.1]
  let p : ℝ → A.graph := fun t => ⟨(MZRaw.prim v (max t 0),v t-z),by
    rw [hvEq _ (le_max_right t 0)]
    exact MZRawDyson.ambient_primitive_graph A S hS hG z (le_max_right t 0)⟩
  have hprim : Continuous (MZRaw.prim v) := continuous_iff_continuousAt.mpr fun t =>
    (MZRaw.prim_der hv t).continuousAt
  have hp : Continuous p := ((hprim.comp (continuous_id.max continuous_const)).prodMk
    (hv.sub continuous_const)).subtype_mk _
  let q : ℝ → L.graph := fun t => MZDysonSuff.graphSource K L (p t)
  have hq : Continuous q := (MZDysonSuff.graphSource_continuous K hK L hL hA).comp hp
  let g : ℝ → H := fun t => L b + (q t).1.2
  refine ⟨g,(continuous_const.add (continuous_snd.comp
    (continuous_subtype_val.comp hq))).continuousOn,?_⟩
  intro t ht
  have hq1 : (q t).1.1 = MZRaw.prim (fun s => (S s z:H)) t := by
    change ((MZRaw.prim v (max t 0):K):H) = _
    rw [max_eq_left ht,hvEq t ht]
    change K.subtypeL (∫ s in (0:ℝ)..t, S s z) = _
    rw [← K.subtypeL.intervalIntegral_comp_comm (((hS.1 z).mono
      (show Icc 0 t ⊆ Ici 0 from fun _ hs => hs.1)).intervalIntegrable_of_Icc ht)]
    rfl
  refine ⟨?_,?_⟩
  · have hh := L.graph.add_mem (L.mem_graph b) (q t).2
    change ((b:H) + _, L b + (q t).1.2) ∈ L.graph at hh
    rwa [hq1] at hh
  · have hh := (p t).2
    obtain ⟨u,hu,hu'⟩ := A.mem_graph_iff.mp hh
    let a : L.domain := ⟨(u.1:H),u.2⟩
    have ha : ((q t).1.1,L a) ∈ L.graph := by
      refine L.mem_graph_iff.mpr ⟨a,?_,rfl⟩
      exact congrArg (fun y : K => (y:H)) hu
    change K.starProjection (L b + (q t).1.2) = (S t z:H)
    have hqa : (q t).1.2 = L a := MZRawDyson.graph_is_functional L (q t).2 ha
    rw [map_add,hqa]
    have hopt : K.starProjection (L a) = (A u:H) := rfl
    rw [hopt,hu']
    change (z:H) + ((v t - z:K):H) = (S t z:H)
    simp only [Submodule.coe_sub]
    change (z:H) + (((S (max t 0) z):H) - (z:H)) = _
    rw [max_eq_left ht]
    abel
theorem correction_dyson (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hA : (MZYosida.rawCompression K L).IsClosed)
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U) (hGU : MZRawDyson.GeneratedBy L U)
    {T C ω : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ ω * ‖(x:H)‖^2)
    (b : L.domain) :
    let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
    let w := fun t => (b:H) + MZRaw.prim (fun s => (S s z:H)) t
    ∃ h : ℝ → H, ContinuousOn h (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (w t,h t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
      ∀ t ∈ Icc 0 T, w t = U t (b:H) - MZRawDyson.forcingU U h t := by
  dsimp only
  let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
  let v := fun t => (S t z:H)
  let w := fun t => (b:H) + MZRaw.prim v t
  change ∃ h : ℝ → H, ContinuousOn h (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (w t,h t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
      ∀ t ∈ Icc 0 T, w t = U t (b:H) - MZRawDyson.forcingU U h t
  obtain ⟨g,hgc,hg⟩ := correction_graph K hK L hL hA S hS hG b
  let h : ℝ → H := fun t => g t-v t
  have hv : ContinuousOn v (Ici 0) := continuous_subtype_val.comp_continuousOn (hS.1 z)
  let vv := fun t => v (max t 0)
  have hvv : Continuous vv := hv.comp_continuous (continuous_id.max continuous_const)
    (fun s => show 0 ≤ max s 0 from le_max_right s 0)
  have hwe (t : ℝ) (ht : 0 ≤ t) : w t = (b:H) + MZRaw.prim vv t := by
    change (b:H) + MZRaw.prim v t = (b:H) + MZRaw.prim vv t
    apply congrArg ((b:H) + ·)
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    change v s = v (max s 0)
    rw [max_eq_left hs.1]
  have hw : ContinuousOn w (Ici 0) := (continuous_const.add
    (continuous_iff_continuousAt.mpr fun s => (MZRaw.prim_der hvv s).continuousAt)).continuousOn.congr
      (fun s hs => hwe s hs)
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
  · let r := fun t => U t (b:H) - MZRawDyson.forcingU U h t
    have hrc : ContinuousOn r (Icc 0 T) :=
      ((hU.1 _).mono (hsub T hT.le)).sub (MZDysonSuff.forcing_continuous U hU hT.le hC hb h hhi)
    apply MZDysonSuff.integrated_equal L hd w r h (hw.mono (hsub T hT.le)) hrc (b:H) ?_
      (MZRawDyson.dyson_integrated_graph L hL U hU hGU hT hC hb (b:H) r h hhi (fun _ _ => rfl))
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he|hp
    · rw [← he]
      simp only [MZRaw.prim,intervalIntegral.integral_same,add_zero,w,sub_self]
      exact L.graph.zero_mem
    · have hInt := MZRawDyson.graph_interval_integral L.graph hL hp w g
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hin hw ht.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hin hgc ht.1))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hg s hs.1.le).1)
      change ((∫ s in (0:ℝ)..t,w s),w t - (b:H) + ∫ s in (0:ℝ)..t, h s) ∈ L.graph
      rw [show w t - (b:H) = ∫ s in (0:ℝ)..t, v s by change (b:H) + _ - (b:H) = _; abel,
        show (∫ s in (0:ℝ)..t, h s) = (∫ s in (0:ℝ)..t, g s) -
        (∫ s in (0:ℝ)..t, v s) from intervalIntegral.integral_sub (hin hgc ht.1) (hin hv ht.1)]
      convert hInt using 2 <;> abel
theorem forcing_add
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    {f g : ℝ → H} (hf : IntegrableOn f (Ioc 0 T)) (hg : IntegrableOn g (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MZRawDyson.forcingU U (f+g) t = MZRawDyson.forcingU U f t + MZRawDyson.forcingU U g t := by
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
  simp_rw [Pi.add_apply,map_add]
  exact intervalIntegral.integral_add (hi hf) (hi hg)

theorem ambient_of_hidden_dyson
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (hA : (MZYosida.rawCompression K L).IsClosed)
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U) (hGU : MZRawDyson.GeneratedBy L U)
    {T C ω : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ ω * ‖(x:H)‖^2)
    (he : ∀ e : Kᗮ, ∃ u : L.domain, MZAmbient.ObsP K u.1 = (e:H))
    (hidden : ∀ x : K, ∃ M : MZRawDyson.DysonMotion K L U T (x:H), M.w = fun t => (S t x:H)) :
    ∃ D : Kᗮ →L[ℂ] H × H,
      (∀ e, D e ∈ L.graph) ∧ (∀ e, MZAmbient.ObsP K (D e).1 = (e:H)) ∧
      ∀ x : H, ∃ y z : K, ∃ M : MZRawDyson.DysonMotion K L U T x,
        let b := D (MZAmbient.toObserved K x)
        (y:H) = x - b.1 ∧
        (z:H) = K.starProjection b.2 ∧
        M.w = fun t => b.1 + (S t y:H) + MZRaw.prim (fun s => (S s z:H)) t := by
  obtain ⟨D,hD,hDO⟩ := MZAmbient.observed_graph_lift K L hL he
  refine ⟨D,hD,hDO,?_⟩
  intro x
  let d := D (MZAmbient.toObserved K x)
  have hObs : MZAmbient.ObsP K d.1 = MZAmbient.ObsP K x := hDO _
  obtain ⟨b,hb₁,hb₂⟩ := L.mem_graph_iff.mp (hD (MZAmbient.toObserved K x))
  change (b:H) = d.1 at hb₁
  change L b = d.2 at hb₂
  have hy : x - (b:H) ∈ K := by
    apply K.starProjection_eq_self_iff.mp
    have hh := (MZAmbient.ObsP K).map_sub x (b:H)
    rw [show MZAmbient.ObsP K (b:H) = MZAmbient.ObsP K x by rw [hb₁,hObs],sub_self] at hh
    change x - (b:H) - K.starProjection (x-(b:H)) = 0 at hh
    exact (sub_eq_zero.mp hh).symm
  let y : K := ⟨x-b.1,hy⟩
  let z : K := ⟨K.starProjection (L b),K.starProjection_apply_mem _⟩
  let w := fun t => (b:H) + MZRaw.prim (fun s => (S s z:H)) t
  obtain ⟨M,hM⟩ := hidden y
  obtain ⟨g,hgc,hgg,hge⟩ := correction_dyson K hK L hL hA S hS hG U hU hGU hT hC hb hd b
  have hgi : IntegrableOn g (Ioc 0 T) := hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw : ContinuousOn w (Icc 0 T) :=
    (((hU.1 (b:H)).mono (show Icc 0 T ⊆ Ici 0 from fun _ hs => hs.1)).sub
      (MZDysonSuff.forcing_continuous U hU hT.le hC hb g hgi)).congr hge
  let N : MZRawDyson.DysonMotion K L U T x := by
    refine ⟨fun t => w t + M.w t, g+M.h, hw.add M.continuous_w, hgi.add M.integrable_h, ?_,?_⟩
    · filter_upwards [M.output,ae_restrict_mem measurableSet_Ioc] with t ht htI
      have hp : (w t,g t) ∈ (MZRawDyson.observedOperator K L).closure.graph := by
        rw [← hPL.graph_closure_eq_closure_graph]
        exact subset_closure (hgg t (Ioc_subset_Icc_self htI))
      exact (MZRawDyson.observedOperator K L).closure.graph.add_mem hp ht
    · intro t ht
      change w t + M.w t = U t x - MZRawDyson.forcingU U (g+M.h) t
      have hwE : w t = U t (b:H) - MZRawDyson.forcingU U g t := hge t ht
      rw [hwE,M.equation t ht,forcing_add U hU hT.le hC hb hgi M.integrable_h ht]
      have hxy : (b:H) + (y:H) = x := by change (b:H) + (x-(b:H)) = x; abel
      rw [← hxy,map_add]
      abel
  refine ⟨y,z,N,?_,?_,?_⟩
  · change x-(b:H) = x-d.1
    rw [hb₁]
  · change K.starProjection (L b) = K.starProjection d.2
    rw [hb₂]
  · ext t
    change w t + M.w t = d.1 + (S t y:H) + MZRaw.prim (fun s => (S s z:H)) t
    rw [hM]
    change (b:H) + _ + _ = _
    rw [hb₁]
    abel
/-- Theorem 1, all-ambient initial-data sufficiency of (R.1), the observed
    range condition, and (R.2). The resulting path is literally (R.3). -/
theorem theorem1_ambient_dyson_sufficiency
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hGU : MZRawDyson.GeneratedBy L U) {T ω lam : ℝ} (hT : 0 < T) (hl : ω < lam)
    (hUbound : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (ω*t) * ‖x‖)
    (hR : ∀ z : K, ∃ a : L.domain, (a:H) ∈ K ∧
      lam • (a:H) - K.starProjection (L a) = (z:H))
    (he : ∀ e : Kᗮ, ∃ u : L.domain, MZAmbient.ObsP K u.1 = (e:H)) :
    ∃ S : ℝ → K →L[ℂ] K,
      MZRawDyson.SemigroupOnPositive S ∧
      MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S ∧
      (∀ t ≥ 0, ∀ x, ‖S t x‖ ≤ Real.exp (ω*t) * ‖x‖) ∧
      ((∃ Cₜ ≥ (0:ℝ), ∀ y : (MZYosida.rawCompression K L).domain, ∃ g : ℝ → H,
        IntegrableOn g (Ioc 0 T) ∧
        (∀ t ∈ Icc 0 T, ((S t y.1:H),g t) ∈ (MZRawDyson.observedOperator K L).graph) ∧
        (∫ t in (0:ℝ)..T, ‖g t‖) ≤ Cₜ * ‖y.1‖) →
       ∃ D : Kᗮ →L[ℂ] H × H,
        (∀ e, D e ∈ L.graph) ∧ (∀ e, MZAmbient.ObsP K (D e).1 = (e:H)) ∧
        ∀ x : H, ∃ y z : K, ∃ M : MZRawDyson.DysonMotion K L U T x,
          let b := D (MZAmbient.toObserved K x)
          (y:H) = x-b.1 ∧ (z:H) = K.starProjection b.2 ∧
          M.w = fun t => b.1 + (S t y:H) + MZRaw.prim (fun s => (S s z:H)) t) := by
  have hd := MZRawDyson.actual_generator_shift_dissipative L U hU hGU hT hUbound
  obtain ⟨hA,hde,S,hS,hG,hb,-⟩ := MZYosida.theorem1_raw_range_sufficiency K hK L hl hd hR
  refine ⟨S,hS,hG,hb,?_⟩
  rintro ⟨Cₜ,hCₜ,hadm⟩
  let C := Real.exp (max ω 0 * T)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) (x : H) : ‖U t x‖ ≤ C * ‖x‖ := by
    refine (hUbound t ht x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg x))
    exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (le_max_right ω 0))
  have hw := MZDysonSuff.hidden_dyson_of_admissible K hK L hL hPL hA hde S hS hG U hU hGU hT hC hCₜ hBound hd hadm
  exact ambient_of_hidden_dyson K hK L hL hPL hA S hS hG U hU hGU hT hC hBound hd he hw
end MZDysonAmbient



