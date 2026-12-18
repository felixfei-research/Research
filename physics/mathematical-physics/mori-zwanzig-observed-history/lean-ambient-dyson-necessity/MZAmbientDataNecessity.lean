import MZRawDysonNecessity
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
open Set MeasureTheory Filter Function
open scoped Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace MZAmbient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ObsP (K : Submodule ℂ H) [K.HasOrthogonalProjection] : H →L[ℂ] H :=
  1 - K.starProjection

theorem obs_fix (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H) :
    ObsP K (ObsP K x) = ObsP K x := by
  change x - K.starProjection x - K.starProjection (x - K.starProjection x) = _
  rw [map_sub, K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x), sub_self,sub_zero]
  rfl

theorem obs_annihilate (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H) :
    ObsP K (K.starProjection x) = 0 := by
  change K.starProjection x - K.starProjection (K.starProjection x) = 0
  rw [K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x),sub_self]

theorem obs_fixed_iff (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H) :
    ObsP K x = x ↔ x ∈ Kᗮ := by
  constructor
  · intro h
    have hq : K.starProjection x = 0 := by
      change x - K.starProjection x = x at h
      abel_nf at h
      exact neg_eq_zero.mp (by simpa [add_comm] using sub_eq_zero.mpr h)
    simpa only [hq,sub_zero] using K.sub_starProjection_mem_orthogonal x
  · intro h
    have hq := K.starProjection_apply_mem x
    have hf : K.starProjection x = 0 := by
      exact K.starProjection_apply_eq_zero_iff.mpr h
    change x - K.starProjection x = x
    rw [hf,sub_zero]

theorem dyson_raw_allH (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hgen : MZRawDyson.GeneratedBy L U)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (x : H) (M : MZRawDyson.DysonMotion K L U T x) :
    ∀ t ∈ Icc 0 T, ∃ u : L.domain,
      (u : H) = MZRaw.prim M.w t ∧ M.w t = x + K.starProjection (L u) := by
  let F := MZRawDyson.observedOperator K L
  intro t ht
  have hg := MZRawDyson.dyson_integrated_graph L hL U hU hgen hT hC hb x M.w M.h
    M.integrable_h M.equation t ht
  obtain ⟨u,hu,hy⟩ := L.mem_graph_iff.mp hg
  change (u : H) = MZRaw.prim M.w t at hu
  change L u = M.w t - x + MZRaw.prim M.h t at hy
  have hobs : (MZRaw.prim M.w t, L u - K.starProjection (L u)) ∈ F.closure.graph := by
    have hh : (u.1,F ⟨u.1,u.2⟩) ∈ F.graph := F.mem_graph ⟨u.1,u.2⟩
    have hp : (u.1,F ⟨u.1,u.2⟩) ∈ F.closure.graph := by
      change (u.1,(MZRawDyson.observedOperator K L) ⟨u.1,u.2⟩) ∈
        (MZRawDyson.observedOperator K L).closure.graph
      rw [← hPL.graph_closure_eq_closure_graph]
      exact subset_closure hh
    change (u.1,L u - K.starProjection (L u)) ∈ F.closure.graph at hp
    rwa [← hu]
  have hie : (MZRaw.prim M.w t,MZRaw.prim M.h t) ∈ F.closure.graph := by
    by_cases hz : t = 0
    · subst t
      simp only [MZRaw.prim,intervalIntegral.integral_same]
      exact F.closure.graph.zero_mem
    have htpos := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hst : Ioc (0:ℝ) t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
    exact MZRawDyson.graph_interval_integral F.closure.graph hPL.closure_isClosed htpos M.w M.h
      (M.continuous_w.integrableOn_Icc.mono_set (hst.trans Ioc_subset_Icc_self))
      (M.integrable_h.mono_set hst) (ae_mono (Measure.restrict_mono hst le_rfl) M.output)
  have hsame := MZRawDyson.graph_is_functional F.closure hobs hie
  refine ⟨u,hu,?_⟩
  calc
    M.w t = x + (L u - MZRaw.prim M.h t) := by rw [hy]; abel
    _ = _ := by rw [← hsame]; abel

def rawAllH (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (T : ℝ) (x : H) (w : ℝ → H) : Prop :=
  ContinuousOn w (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∃ u : L.domain,
      (u : H) = MZRaw.prim w t ∧ w t = x + K.starProjection (L u)

theorem raw_observed_constant {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T : ℝ} {x : H} {w : ℝ → H} (h : rawAllH K L T x w) :
    ∀ t ∈ Icc 0 T, ObsP K (w t) = ObsP K x := by
  intro t ht
  obtain ⟨u,hu,hEq⟩ := h.2 t ht
  rw [hEq,map_add,obs_annihilate,add_zero]

theorem exact_original_observed_range {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T : ℝ} (hT : 0 < T)
    (he : ∀ x : H, ∃ w, rawAllH K L T x w) :
    ∀ e : Kᗮ, ∃ u : L.domain, ObsP K u.1 = (e : H) := by
  intro e
  obtain ⟨w,hw⟩ := he e.1
  obtain ⟨u,hu,-⟩ := hw.2 T ⟨hT.le,le_rfl⟩
  have hInt : IntervalIntegrable w volume 0 T := hw.1.intervalIntegrable_of_Icc hT.le
  have hQ : ObsP K u.1 = T • (e : H) := by
    rw [hu,MZRaw.prim, ← (ObsP K).intervalIntegral_comp_comm hInt]
    have hConst : (∫ s in (0:ℝ)..T, (e:H)) = T • (e:H) := by
      rw [intervalIntegral.integral_const,sub_zero]
    rw [← hConst]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    exact (raw_observed_constant hw s hs).trans ((obs_fixed_iff K e.1).mpr e.2)
  refine ⟨(T⁻¹ : ℝ) • u, ?_⟩
  change ObsP K (T⁻¹ • (u : H)) = _
  rw [show ObsP K (T⁻¹ • (u : H)) = T⁻¹ • ObsP K u.1 from
    ((ObsP K).restrictScalars ℝ).map_smul _ _,hQ,smul_smul, inv_mul_cancel₀ hT.ne',one_smul]
theorem hilbert_linear_lift
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (hA : Surjective A) :
    ∃ R : F →L[ℂ] E, ∀ x, A (R x) = x := by
  let N := LinearMap.ker (A : E →ₗ[ℂ] F)
  letI : CompleteSpace N := (show IsClosed (N : Set E) from isClosed_eq A.continuous continuous_const).completeSpace_coe
  let r := A.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.mpr hA)
  let q := (Nᗮ).starProjection
  have hq (x : E) : A (q x) = A x := by
    have hh := N.sub_starProjection_mem_orthogonal x
    have hqq : q x = x - N.starProjection x :=
      (Nᗮ).eq_starProjection_of_mem_of_inner_eq_zero hh (by
        intro w hw
        have hw' : N.starProjection x ∈ N := N.starProjection_apply_mem _
        rw [show x - (x - N.starProjection x) = N.starProjection x by abel]
        exact hw _ hw')
    rw [hqq,map_sub,show A (N.starProjection x) = 0 from N.starProjection_apply_mem x,sub_zero]
  let R₀ : F → E := fun x => q (r x)
  have hR (x : F) : A (R₀ x) = x := (hq (r x)).trans (r.right_inv x)
  have hMem (x : F) : R₀ x ∈ Nᗮ := (Nᗮ).starProjection_apply_mem _
  have hInj : ∀ {x y : E}, x ∈ Nᗮ → y ∈ Nᗮ → A x = A y → x = y := by
    intro x y hx hy he
    have hm : x-y ∈ N ⊓ Nᗮ := ⟨by change A (x-y)=0; rw [map_sub,he,sub_self],
      (Nᗮ).sub_mem hx hy⟩
    rw [N.inf_orthogonal_eq_bot] at hm
    exact sub_eq_zero.mp hm
  let Rlin : F →ₗ[ℂ] E :=
    { toFun := R₀
      map_add' := fun x y => hInj (hMem _) ((Nᗮ).add_mem (hMem _) (hMem _))
        (by rw [hR,map_add,hR,hR])
      map_smul' := fun c x => hInj (hMem _) ((Nᗮ).smul_mem c (hMem _))
        (by rw [hR,map_smul,hR];rfl) }
  let R := Rlin.mkContinuous (r.nnnorm : ℝ) fun x => by
    change ‖q (r x)‖ ≤ _
    exact ((Nᗮ).norm_starProjection_apply_le (r x)).trans (r.bound x)
  exact ⟨R,hR⟩

def graphHilbert (L : H →ₗ.[ℂ] H) : Submodule ℂ (WithLp 2 (H × H)) :=
  L.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toLinearEquiv.toLinearMap

def graphEmbedding (L : H →ₗ.[ℂ] H) : graphHilbert L →L[ℂ] H × H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap.comp (graphHilbert L).subtypeL

theorem closed_graphHilbert (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) :
    IsClosed (graphHilbert L : Set (WithLp 2 (H × H))) :=
  hL.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous

theorem observed_graph_lift (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (he : ∀ e : Kᗮ, ∃ u : L.domain, ObsP K u.1 = (e : H)) :
    ∃ D : Kᗮ →L[ℂ] H × H,
      (∀ e, D e ∈ L.graph) ∧ (∀ e, ObsP K (D e).1 = (e : H)) := by
  letI : CompleteSpace (graphHilbert L) := (closed_graphHilbert L hL).completeSpace_coe
  letI : CompleteSpace (Kᗮ) := K.isClosed_orthogonal.completeSpace_coe
  let E := graphEmbedding L
  let A : graphHilbert L →L[ℂ] Kᗮ :=
    ((ObsP K).comp ((ContinuousLinearMap.fst ℂ H H).comp E)).codRestrict (Kᗮ)
      (fun x => K.sub_starProjection_mem_orthogonal (E x).1)
  have hA : Surjective A := by
    intro e
    obtain ⟨u,hu⟩ := he e
    let a := (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm (u.1,L u)
    have ha : a ∈ graphHilbert L := by
      change (WithLp.prodContinuousLinearEquiv 2 ℂ H H) a ∈ L.graph
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact L.mem_graph u
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    have hEa : E (⟨a,ha⟩ : graphHilbert L) = (u.1,L u) :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).apply_symm_apply _
    change ObsP K (E ⟨a,ha⟩).1 = e.1
    rw [hEa]
    exact hu
  obtain ⟨R,hR⟩ := hilbert_linear_lift A hA
  refine ⟨E.comp R,fun e => (R e).2,fun e => ?_⟩
  exact congrArg (fun x : Kᗮ => (x : H)) (hR e)
theorem lift_classical_correction
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    {L : H →ₗ.[ℂ] H} (hL : L.IsClosed) {T ω : ℝ} (hT : 0 < T)
    (hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2)
    (M : ∀ x : K, MZRaw.RawMotion K L.graph T x)
    (b : L.domain) :
    let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
    let w := fun t => (b : H) + MZRaw.prim (M z).w t
    rawAllH K L T b w ∧
      ∀ t ∈ Icc 0 T, ∃ v : L.domain, (v : H) = w t ∧
        HasDerivAt w (K.starProjection (L v)) t := by
  dsimp only
  let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
  let N := M z
  let w := fun t => (b : H) + MZRaw.prim N.w t
  change rawAllH K L T b w ∧
    ∀ t ∈ Icc 0 T, ∃ v : L.domain, (v : H) = w t ∧ HasDerivAt w (K.starProjection (L v)) t
  have hp : Continuous (MZRaw.prim N.w) := continuous_iff_continuousAt.mpr
    fun t => (MZRaw.prim_der N.continuous_w t).continuousAt
  have hw : Continuous w := continuous_const.add hp
  obtain ⟨R,hR,hR'⟩ := MZRawDyson.global_primitive_bound K hT hd M hL
  have hIntGraph (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ v, (MZRaw.prim w t,v) ∈ L.graph ∧ K.starProjection v = w t-b.1 := by
    by_cases ht₀ : t = 0
    · subst t
      refine ⟨0,?_,?_⟩
      · simp only [MZRaw.prim,intervalIntegral.integral_same]
        exact L.graph.zero_mem
      · simp [w,MZRaw.prim]
    have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
    let f := fun s => (MZRaw.prim N.w s, N.w s - (z : H))
    have hf : Continuous f := hp.prodMk (N.continuous_w.sub continuous_const)
    have hfr : ∀ s ∈ Ioc (0:ℝ) t, ∃ r, ‖r‖ ≤ R * ‖z‖ ∧
        ((f s).1,r) ∈ L.graph ∧ K.starProjection r = (f s).2 := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
      refine ⟨N.u s,hR' s hsT z,N.rawGraph s hsT,?_⟩
      change K.starProjection (N.u s) = N.w s - (z : H)
      rw [N.equation s hsT]
      abel
    obtain ⟨v,hv,hvQ⟩ := MZRaw.projectedGraph_integral L.graph hL K.starProjection _ t htpos
      f hf.continuousOn hfr
    have hfi : IntervalIntegrable f volume 0 t := hf.intervalIntegrable _ _
    let V := MZRaw.prim (MZRaw.prim N.w) t
    have hA : (∫ s in (0:ℝ)..t, f s).1 = V :=
      ((ContinuousLinearMap.fst ℂ H H).intervalIntegral_comp_comm hfi).symm
    have hB : (∫ s in (0:ℝ)..t, f s).2 = MZRaw.prim N.w t - t • (z : H) := by
      change (ContinuousLinearMap.snd ℂ H H) (∫ s in (0:ℝ)..t, f s) = _
      rw [← (ContinuousLinearMap.snd ℂ H H).intervalIntegral_comp_comm hfi]
      change (∫ s in (0:ℝ)..t, N.w s - (z : H)) = _
      rw [intervalIntegral.integral_sub (N.continuous_w.intervalIntegrable _ _)
        (intervalIntegrable_const), intervalIntegral.integral_const, sub_zero]
      rfl
    have hJ : MZRaw.prim w t = t • (b : H) + V := by
      unfold MZRaw.prim
      rw [show w = fun t => (b : H) + MZRaw.prim N.w t from rfl,
        intervalIntegral.integral_add intervalIntegrable_const (hp.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero]
      rfl
    refine ⟨t • L b + v, ?_, ?_⟩
    · rw [hJ,← hA]
      exact (L.graph.restrictScalars ℝ).add_mem
        ((L.graph.restrictScalars ℝ).smul_mem t (L.mem_graph b)) hv
    · rw [map_add, show K.starProjection (t • L b) = t • (z : H) from
        (K.starProjection.restrictScalars ℝ).map_smul t (L b),hvQ,hB]
      change t • (z : H) + (MZRaw.prim N.w t - t • (z : H)) =
        (b : H) + MZRaw.prim N.w t - (b : H)
      abel
  constructor
  · refine ⟨hw.continuousOn, fun t ht => ?_⟩
    obtain ⟨v,hv,hQ⟩ := hIntGraph t ht
    obtain ⟨u,hu,hu'⟩ := L.mem_graph_iff.mp hv
    change L u = v at hu'
    exact ⟨u,hu,by rw [hu',hQ]; abel⟩
  · intro t ht
    have hg : (w t,L b + N.u t) ∈ L.graph := L.graph.add_mem (L.mem_graph b) (N.rawGraph t ht)
    obtain ⟨v,hv,hLv⟩ := L.mem_graph_iff.mp hg
    change L v = L b + N.u t at hLv
    refine ⟨v,hv,?_⟩
    have hd' := (MZRaw.prim_der N.continuous_w t).const_add (b:H)
    change HasDerivAt w (N.w t) t at hd'
    rwa [hLv,map_add, ← N.equation t ht]
theorem raw_add {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T : ℝ} {x y : H} {f g : ℝ → H}
    (hf : rawAllH K L T x f) (hg : rawAllH K L T y g) :
    rawAllH K L T (x+y) (fun t => f t + g t) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro t ht
  obtain ⟨a,ha,ha'⟩ := hf.2 t ht
  obtain ⟨b,hb,hb'⟩ := hg.2 t ht
  have hst : Icc 0 t ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨a+b,?_,?_⟩
  · change (a:H)+(b:H) = _
    rw [ha,hb,MZRaw.prim,MZRaw.prim,MZRaw.prim,
      intervalIntegral.integral_add ((hf.1.mono hst).intervalIntegrable_of_Icc ht.1)
        ((hg.1.mono hst).intervalIntegrable_of_Icc ht.1)]
  · dsimp only
    rw [ha',hb',show L (a+b) = L a + L b from L.toFun.map_add a b,map_add]
    abel

theorem raw_sub {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T : ℝ} {x y : H} {f g : ℝ → H}
    (hf : rawAllH K L T x f) (hg : rawAllH K L T y g) :
    rawAllH K L T (x-y) (fun t => f t - g t) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  intro t ht
  obtain ⟨a,ha,ha'⟩ := hf.2 t ht
  obtain ⟨b,hb,hb'⟩ := hg.2 t ht
  have hst : Icc 0 t ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨a-b,?_,?_⟩
  · change (a:H)-(b:H) = _
    rw [ha,hb,MZRaw.prim,MZRaw.prim,MZRaw.prim,
      intervalIntegral.integral_sub ((hf.1.mono hst).intervalIntegrable_of_Icc ht.1)
        ((hg.1.mono hst).intervalIntegrable_of_Icc ht.1)]
  · dsimp only
    rw [ha',hb',show L (a-b) = L a - L b from L.toFun.map_sub a b,map_sub]
    abel

theorem rawHidden_to_motion {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T : ℝ} (hT : 0 < T) {x : K} {w : ℝ → H}
    (hr : rawAllH K L T x w) :
    ∃ N : MZRaw.RawMotion K L.graph T x, EqOn N.w w (Icc 0 T) := by
  let W := fun t => w (projIcc 0 T hT.le t)
  have hW : Continuous W := hr.1.restrict.comp continuous_projIcc
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : W t = w t :=
    congrArg (fun s : Icc (0:ℝ) T => w s.1) (projIcc_of_mem hT.le ht)
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) : MZRaw.prim W t = MZRaw.prim w t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact heq s ⟨hs.1,hs.2.trans ht.2⟩
  let v (t : ℝ) (ht : t ∈ Icc 0 T) := (hr.2 t ht).choose
  let u (t : ℝ) := if ht : t ∈ Icc 0 T then L (v t ht) else 0
  have hin (t : ℝ) (ht : t ∈ Icc 0 T) : W t ∈ K := by
    rw [heq t ht,(hr.2 t ht).choose_spec.2]
    exact K.add_mem x.2 (K.starProjection_apply_mem _)
  refine ⟨⟨W,u,hW,hin,?_,?_,?_⟩,heq⟩
  · intro t ht
    apply K.starProjection_eq_self_iff.mp
    unfold MZRaw.prim
    rw [← K.starProjection.intervalIntegral_comp_comm (hW.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact K.starProjection_eq_self_iff.mpr (hin s ⟨hs.1,hs.2.trans ht.2⟩)
  · intro t ht
    rw [hJ t ht, show u t = L (v t ht) from dif_pos ht, ← (hr.2 t ht).choose_spec.1]
    exact L.mem_graph (v t ht)
  · intro t ht
    rw [heq t ht, show u t = L (v t ht) from dif_pos ht]
    exact (hr.2 t ht).choose_spec.2

theorem raw_ambient_unique {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T ω : ℝ} (hT : 0 < T)
    (hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2)
    {x : H} {f g : ℝ → H}
    (hf : rawAllH K L T x f) (hg : rawAllH K L T x g) :
    EqOn f g (Icc 0 T) := by
  have hzero : rawAllH K L T ((0:K):H) (fun t => f t-g t) := by
    simpa only [sub_self] using raw_sub hf hg
  obtain ⟨N,hN⟩ := rawHidden_to_motion hT hzero
  let O : MZRaw.RawMotion K L.graph T ((0:K):H) :=
    ⟨0,0,continuous_const,by simp,by simp [MZRaw.prim],by simp [MZRaw.prim],by simp⟩
  intro t ht
  have h := MZRaw.motion_unique hd (MZRawDyson.graph_is_functional L) N O ht
  have h' : f t-g t = 0 := (hN ht).symm.trans h
  exact sub_eq_zero.mp h'

theorem canonical_affine_path
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    {L : H →ₗ.[ℂ] H} (hL : L.IsClosed) {T ω : ℝ} (hT : 0 < T)
    (hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2)
    (M : ∀ x : K, MZRaw.RawMotion K L.graph T x)
    (x : H) (b : L.domain) (hb : ObsP K (b : H) = ObsP K x) :
    let y : K := ⟨x-b.1, by
      have h := (ObsP K).map_sub x b.1
      rw [hb,sub_self] at h
      change x-b.1-K.starProjection (x-b.1)=0 at h
      exact K.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm⟩
    let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
    rawAllH K L T x (fun t => (b : H) + (M y).w t + MZRaw.prim (M z).w t) := by
  dsimp only
  let y : K := ⟨x-b.1,by
    have h := (ObsP K).map_sub x b.1
    rw [hb,sub_self] at h
    change x-b.1-K.starProjection (x-b.1)=0 at h
    exact K.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm⟩
  let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
  change rawAllH K L T x (fun t => (b:H) + (M y).w t + MZRaw.prim (M z).w t)
  have hy : rawAllH K L T (y:H) (M y).w := by
    refine ⟨(M y).continuous_w.continuousOn,?_⟩
    intro t ht
    obtain ⟨v,hv,hLv⟩ := L.mem_graph_iff.mp ((M y).rawGraph t ht)
    refine ⟨v,hv,?_⟩
    change L v = (M y).u t at hLv
    rw [hLv]
    exact (M y).equation t ht
  have h := raw_add (lift_classical_correction K hL hT hd M b).1 hy
  have hinit : (b : H)+(y:H) = x := by change (b:H)+(x-b.1)=x; abel
  rw [hinit] at h
  convert h using 1
  ext t
  abel
def toObserved (K : Submodule ℂ H) [K.HasOrthogonalProjection] : H →L[ℂ] Kᗮ :=
  (ObsP K).codRestrict (Kᗮ) (fun x => K.sub_starProjection_mem_orthogonal x)

def toHidden (K : Submodule ℂ H) [K.HasOrthogonalProjection] : H →L[ℂ] K :=
  K.starProjection.codRestrict K (K.starProjection_apply_mem)

def localJ (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T ω : ℝ} (hT : 0 < T)
    (hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2)
    (M : ∀ x : K, MZRaw.RawMotion K L.graph T x) (t : ℝ) : K →L[ℂ] H :=
  MZRaw.chosenJ (MZRawDyson.graph_is_functional L) hd M hT (projIcc (0:ℝ) T hT.le t).2

theorem localJ_eval (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {T ω : ℝ} (hT : 0 < T)
    (hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2)
    (M : ∀ x : K, MZRaw.RawMotion K L.graph T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : K) :
    localJ K hT hd M t x = MZRaw.prim (M x).w t := by
  unfold localJ MZRaw.chosenJ
  rw [LinearMap.mkContinuous_apply]
  simp only [MZRaw.chosenJ₀, LinearMap.coe_mk, AddHom.coe_mk]
  have q : (projIcc 0 T hT.le t).1 = t :=
    congrArg Subtype.val (projIcc_of_mem hT.le ht)
  rw [q]

/-- Exact whole-space raw-path reconstruction and bounded output from all-data Dyson solvability. -/
structure AmbientRealization
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (L : H →ₗ.[ℂ] H) (T : ℝ) where
  lift : Kᗮ →L[ℂ] H × H
  lift_graph : ∀ e, lift e ∈ L.graph
  lift_observed : ∀ e, ObsP K (lift e).1 = (e : H)
  rawHidden : ℝ → K →L[ℂ] K
  rawHidden_solution : ∀ x : K, rawAllH K L T x (fun t => (rawHidden t x : H))
  rawAmbient : ℝ → H →L[ℂ] H
  rawAmbient_solution : ∀ x, rawAllH K L T x (fun t => rawAmbient t x)
  rawAmbient_unique : ∀ x w, rawAllH K L T x w → EqOn w (fun t => rawAmbient t x) (Icc 0 T)
  reconstruction : ∀ x t, t ∈ Icc 0 T →
    let b := lift (toObserved K x)
    ∃ y : K, (y:H) = x-b.1 ∧
      rawAmbient t x = b.1 + (rawHidden t y : H) +
        MZRaw.prim (fun s => (rawHidden s (toHidden K b.2) : H)) t
  output : H →L[ℂ] Lp H 1 (volume.restrict (Ioc 0 T))
  output_graph : ∀ x, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    (rawAmbient t x, output x t) ∈ (MZRawDyson.observedOperator K L).closure.graph
  output_bound : ∀ x, (∫ t in (0:ℝ)..T, ‖output x t‖) ≤ ‖output‖ * ‖x‖

set_option maxHeartbeats 450000 in
theorem theorem1_full_ambient_dyson_necessity
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hgen : MZRawDyson.GeneratedBy L U)
    {T ω : ℝ} (hT : 0 < T)
    (hUb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (ω*t) * ‖x‖)
    (hex : ∀ x : H, Nonempty (MZRawDyson.DysonMotion K L U T x)) :
    Nonempty (AmbientRealization K L T) := by
  classical
  letI : CompleteSpace K := hK.completeSpace_coe
  let M := fun x : H => Classical.choice (hex x)
  have hd₀ := MZRawDyson.actual_generator_shift_dissipative L U hU hgen hT hUb
  have hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2 := by
    intro a b h
    obtain ⟨u,hu,hb⟩ := L.mem_graph_iff.mp h
    simpa only [hu,hb] using hd₀ u
  have hB : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (|ω| * T) * ‖x‖ := by
    intro t ht x
    refine (hUb t ht x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  have hR x : rawAllH K L T x (M x).w := ⟨(M x).continuous_w,
    dyson_raw_allH K L hL hPL U hU hgen hT (Real.exp_pos _).le hB x (M x)⟩
  have hRange := exact_original_observed_range hT (fun x => ⟨(M x).w,hR x⟩)
  obtain ⟨D,hD,hDP⟩ := observed_graph_lift K L hL hRange
  let Bpair : H →L[ℂ] H × H := D.comp (toObserved K)
  let B : H →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp Bpair
  let C : H →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp Bpair
  have hbP x : ObsP K (B x) = ObsP K x := hDP (toObserved K x)
  let R : H →L[ℂ] K := ((1 : H →L[ℂ] H)-B).codRestrict K (by
    intro x
    change x-B x ∈ K
    apply K.starProjection_eq_self_iff.mp
    have h := (ObsP K).map_sub x (B x)
    rw [hbP,sub_self] at h
    change x-B x-K.starProjection (x-B x)=0 at h
    exact (sub_eq_zero.mp h).symm)
  let V : H →L[ℂ] K := (toHidden K).comp C
  let N := fun x : K => (rawHidden_to_motion hT (hR x)).choose
  clear_value N
  let S := MZRawDyson.localS K hT hd N
  let J := localJ K hT hd N
  let W : ℝ → H →L[ℂ] H :=
    fun t => B + K.subtypeL.comp ((S t).comp R) + (J t).comp V
  have hS (x : K) (t : ℝ) (ht : t ∈ Icc 0 T) : (S t x : H) = (N x).w t :=
    MZRawDyson.localS_eval K hT hd N ht x
  have hJ (x : K) (t : ℝ) (ht : t ∈ Icc 0 T) : J t x = MZRaw.prim (N x).w t :=
    localJ_eval K hT hd N ht x
  have hprim (x : K) (t : ℝ) (ht : t ∈ Icc 0 T) :
      MZRaw.prim (fun s => (S s x : H)) t = MZRaw.prim (N x).w t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hS x s ⟨hs.1,hs.2.trans ht.2⟩
  have hF x : rawAllH K L T x
      (fun t => B x + (N (R x)).w t + MZRaw.prim (N (V x)).w t) := by
    have hg : (B x,C x) ∈ L.graph := hD (toObserved K x)
    obtain ⟨b,hb,hbc⟩ := L.mem_graph_iff.mp hg
    change (b:H) = B x at hb
    change L b = C x at hbc
    have hP : ObsP K b.1 = ObsP K x := hb ▸ hbP x
    have he := canonical_affine_path K hL hT hd N x b hP
    dsimp only at he
    have hmem : x-b.1 ∈ K := by rw [hb]; exact (R x).2
    have hR' : (⟨x-b.1, hmem⟩ : K) = R x :=
      Subtype.ext (by change x-b.1 = x-B x; rw [hb])
    have hV' : (⟨K.starProjection (L b), K.starProjection_apply_mem _⟩ : K) = V x :=
      Subtype.ext (by change K.starProjection (L b) = K.starProjection (C x); rw [hbc])
    have hrw : (N ⟨x-b.1,hmem⟩).w = (N (R x)).w :=
      congrArg (fun u : K => (N u).w) hR'
    have hvw : (N ⟨K.starProjection (L b),K.starProjection_apply_mem _⟩).w = (N (V x)).w :=
      congrArg (fun u : K => (N u).w) hV'
    change rawAllH K L T x
      (fun t => (b:H) + (N ⟨x-b.1,hmem⟩).w t +
        MZRaw.prim (N ⟨K.starProjection (L b),K.starProjection_apply_mem _⟩).w t) at he
    rwa [hrw,hvw,hb] at he
  have hWeq (x : H) (t : ℝ) (ht : t ∈ Icc 0 T) :
      W t x = B x + (N (R x)).w t + MZRaw.prim (N (V x)).w t := by
    change B x + (S t (R x) : H) + J t (V x) = _
    rw [hS _ _ ht,hJ _ _ ht]
  have hWraw x : rawAllH K L T x (fun t => W t x) := by
    have hi := hF x
    refine ⟨hi.1.congr (fun t ht => hWeq x t ht),?_⟩
    intro t ht
    obtain ⟨u,hu,hu'⟩ := hi.2 t ht
    refine ⟨u,hu.trans ?_,(hWeq x t ht).trans hu'⟩
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (hWeq x s ⟨hs.1,hs.2.trans ht.2⟩).symm
  have heq (x : H) : EqOn (M x).w (fun t => W t x) (Icc 0 T) :=
    raw_ambient_unique hT hd (hR x) (hWraw x)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let F := (MZRawDyson.observedOperator K L).closure
  let Y : H → Lp H 1 μ :=
    fun x => (memLp_one_iff_integrable.mpr (M x).integrable_h).toLp (M x).h
  have hY (x : H) : ∀ᵐ t ∂μ, (W t x,Y x t) ∈ F.graph := by
    have hy : (Y x : ℝ → H) =ᵐ[μ] (M x).h :=
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (M x).integrable_h)
    filter_upwards [(M x).output,hy,ae_restrict_mem measurableSet_Ioc] with t hgraph ht₁ ht₂
    have h := heq x (Ioc_subset_Icc_self ht₂)
    change (M x).w t = W t x at h
    rw [← h,ht₁]
    exact hgraph
  let A := MZRawDyson.outputCLM F hPL.closure_isClosed W Y hY
  refine ⟨⟨D,hD,hDP,S,?_,W,hWraw,fun x w hw => raw_ambient_unique hT hd hw (hWraw x),
    ?_,A,hY,?_⟩⟩
  · intro x
    refine ⟨(N x).continuous_w.continuousOn.congr (fun t ht => hS x t ht),?_⟩
    intro t ht
    obtain ⟨v,hv,hl⟩ := L.mem_graph_iff.mp ((N x).rawGraph t ht)
    refine ⟨v,hv.trans ((hprim x t ht).symm),?_⟩
    change L v = (N x).u t at hl
    change (S t x:H) = _
    rw [hS _ _ ht,hl]
    exact (N x).equation t ht
  · intro x t ht
    refine ⟨R x,rfl,?_⟩
    change W t x = B x + (S t (R x):H) + MZRaw.prim (fun s => (S s (V x):H)) t
    rw [hWeq x t ht,hS _ _ ht,hprim _ _ ht]
  · intro x
    rw [intervalIntegral.integral_of_le hT.le, ← L1.norm_eq_integral_norm]
    exact A.le_opNorm x
end MZAmbient
