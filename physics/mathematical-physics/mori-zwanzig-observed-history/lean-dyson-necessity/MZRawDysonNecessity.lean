import MZRawRangeNecessity
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter MeasureTheory
open scoped Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MZRawDyson
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def GeneratedBy (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H) : Prop :=
  ∀ x y : H, (x,y) ∈ L.graph ↔
    HasDerivWithinAt (fun t => U t x) y (Ici 0) 0

def SemigroupOnPositive (U : ℝ → H →L[ℂ] H) : Prop :=
  (∀ x, ContinuousOn (fun t => U t x) (Ici 0)) ∧
  (∀ x, U 0 x = x) ∧ (∀ t ≥ 0, ∀ s ≥ 0, ∀ x, U t (U s x) = U (t+s) x)

def primitiveU (U : ℝ → H →L[ℂ] H) (t : ℝ) (x : H) :=
  ∫ r in (0:ℝ)..t, U r x

theorem ambient_primitive_graph (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hU : SemigroupOnPositive U) (hgen : GeneratedBy L U) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    (primitiveU U t x, U t x - x) ∈ L.graph := by
  obtain ⟨hc,h0,hsg⟩ := hU
  let v := fun s => U (max s 0) x
  have hv : Continuous v := (hc x).comp_continuous (continuous_id.max continuous_const)
    (fun z => show 0 ≤ max z 0 from le_max_right _ _)
  have hV (s : ℝ) (hs : 0 ≤ s) : v s = U s x := by simp [v, max_eq_left hs]
  have hJ (s : ℝ) (hs : 0 ≤ s) : MZRaw.prim v s = primitiveU U s x := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact hV r hr.1
  have hsem (s : ℝ) (hs : 0 ≤ s) :
      U s (primitiveU U t x) = MZRaw.prim v (t+s) - MZRaw.prim v s := by
    unfold primitiveU
    rw [← (U s).intervalIntegral_comp_comm
      (((hc x).mono (show Icc 0 t ⊆ Ici 0 from fun _ h => h.1)).intervalIntegrable_of_Icc ht),
      ← MZRaw.prim_restart hv s t]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    change U s (U r x) = v (r+s)
    exact (hsg s hs r hr.1 x).trans (by rw [hV _ (add_nonneg hr.1 hs), add_comm])
  apply (hgen _ _).mpr
  have hshift : HasDerivAt (fun s : ℝ => t+s) 1 0 := (hasDerivAt_id 0).const_add t
  have hd0 : HasDerivAt (MZRaw.prim v) (v t) ((fun s : ℝ => t+s) 0) := by simpa using MZRaw.prim_der hv t
  have hd := (hd0.scomp 0 hshift).sub (MZRaw.prim_der hv 0)
  have hdd : HasDerivAt (fun s => MZRaw.prim v (t+s) - MZRaw.prim v s) (U t x-x) 0 := by
    simpa [Function.comp_apply, hV _ ht, hV 0 le_rfl, h0] using hd
  exact hdd.hasDerivWithinAt.congr hsem (hsem 0 le_rfl)
def cutTime (T : ℝ) (t : ℝ) : ℝ := min T (max t 0)

theorem joint_clamped (U : ℝ → H →L[ℂ] H) (hU : SemigroupOnPositive U)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖) :
    Continuous (fun p : ℝ × H => U (cutTime T p.1) p.2) := by
  have ht : ∀ s, cutTime T s ∈ Icc 0 T :=
    fun s => ⟨le_min hT (le_max_right _ _), min_le_left _ _⟩
  have hv : Continuous (cutTime T) := continuous_const.min (continuous_id.max continuous_const)
  rw [continuous_iff_continuousAt]
  intro p
  let f := fun q : ℝ × H => U (cutTime T q.1) q.2
  let g := fun q : ℝ × H => U (cutTime T q.1) p.2
  have hg : Continuous g := (hU.1 p.2).comp_continuous (hv.comp continuous_fst)
    (fun q => (ht q.1).1)
  change Tendsto f (𝓝 p) (𝓝 (f p))
  have he : Tendsto (fun q => f q - g q) (𝓝 p) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun q => norm_nonneg _) ?_
      (show Tendsto (fun q : ℝ × H => C * ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) by
        have hp : Continuous (fun q : ℝ × H => C * ‖q.2 - p.2‖) := by fun_prop
        have ht₁ := hp.continuousAt (x := p)
        change Tendsto (fun q : ℝ × H => C * ‖q.2 - p.2‖) (𝓝 p) (𝓝 (C * ‖p.2-p.2‖)) at ht₁
        simpa only [sub_self,norm_zero,mul_zero] using ht₁)
    intro q
    change ‖U (cutTime T q.1) q.2 - U (cutTime T q.1) p.2‖ ≤ _
    rw [← map_sub]
    exact hb _ (ht q.1) _
  have h := he.add hg.continuousAt
  simpa [f,g,sub_add_cancel] using h

theorem graph_interval_integral (G : Submodule ℂ (H × H))
    (hc : IsClosed (G : Set (H × H))) {t : ℝ} (ht : 0 < t) (x y : ℝ → H)
    (hx : IntegrableOn x (Ioc 0 t)) (hy : IntegrableOn y (Ioc 0 t))
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 t), (x s,y s) ∈ G) :
    ((∫ s in (0:ℝ)..t, x s),(∫ s in (0:ℝ)..t, y s)) ∈ G := by
  have hxy := hx.prodMk hy
  have hvol : volume (Ioc (0 : ℝ) t) = ENNReal.ofReal t := by simp
  have h' := (G.restrictScalars ℝ).convex.set_average_mem hc
    (by rwa [hvol, ENNReal.ofReal_ne_zero_iff]) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    h hxy
  rw [setAverage_eq] at h'
  have hr : volume.real (Ioc (0:ℝ) t) = t := by
    change (volume (Ioc (0:ℝ) t)).toReal = t
    rw [hvol, ENNReal.toReal_ofReal ht.le]
  rw [hr] at h'
  have h'' := (G.restrictScalars ℝ).smul_mem t h'
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h''
  have hp : (∫ s in (0:ℝ)..t, (x s,y s)) = ((∫ s in (0:ℝ)..t, x s),(∫ s in (0:ℝ)..t, y s)) := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_of_le ht.le]
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℂ H H).integral_comp_comm hxy).symm
    · exact ((ContinuousLinearMap.snd ℂ H H).integral_comp_comm hxy).symm
  rw [← hp, intervalIntegral.integral_of_le ht.le]
  exact h''
def forcingU (U : ℝ → H →L[ℂ] H) (h : ℝ → H) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, U (t-r) (h r)

theorem duhamel_fubini (U : ℝ → H →L[ℂ] H) (hU : SemigroupOnPositive U)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (h : ℝ → H) (hh : IntegrableOn h (Ioc 0 T)) :
    IntegrableOn (fun s => primitiveU U (T-s) (h s)) (Ioc 0 T) ∧
    IntegrableOn (forcingU U h) (Ioc 0 T) ∧
    MZRaw.prim (forcingU U h) T =
      ∫ s in (0:ℝ)..T, primitiveU U (T-s) (h s) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let k : ℝ × ℝ → H := fun p => U (cutTime T (p.1-p.2)) (h p.2)
  let D : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let f := D.indicator k
  have hc := joint_clamped U hU hT.le hC hb
  have hk : AEStronglyMeasurable k (μ.prod μ) := hc.comp_aestronglyMeasurable
    ((((continuous_fst.sub continuous_snd) : Continuous (fun p : ℝ × ℝ => p.1 - p.2)).aestronglyMeasurable).prodMk
      hh.aestronglyMeasurable.comp_snd)
  have hkint : Integrable k (μ.prod μ) := by
    have hn : Integrable (fun p : ℝ × ℝ => C * ‖h p.2‖) (μ.prod μ) :=
      (integrable_const C : Integrable (fun _ : ℝ => C) μ).mul_prod hh.norm
    apply hn.mono' hk
    exact Eventually.of_forall fun p =>
      hb _ ⟨le_min hT.le (le_max_right _ _), min_le_left _ _⟩ _
  have hD : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have hf : Integrable f (μ.prod μ) := hkint.indicator hD
  have hcut {x : ℝ} (hx : x ∈ Icc 0 T) : cutTime T x = x := by simp [cutTime,hx.1,hx.2]
  have hleft : ∀ r ∈ Ioc (0:ℝ) T, (∫ s, f (r,s) ∂μ) = forcingU U h r := by
    intro r hr
    change (∫ s, (Iic r).indicator (fun s => k (r,s)) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        forcingU, intervalIntegral.integral_of_le hr.1.le]
    have he : Iic r ∩ Ioc (0:ℝ) T = Ioc 0 r := by
      ext s
      constructor
      · exact fun hs => ⟨hs.2.1,hs.1⟩
      · exact fun hs => ⟨hs.2,⟨hs.1,hs.2.trans hr.2⟩⟩
    rw [he]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change U (cutTime T (r-s)) (h s) = _
    rw [hcut ⟨by linarith [hs.2], by linarith [hs.1,hr.2]⟩]
  have hright : ∀ s ∈ Ioc (0:ℝ) T, (∫ r, f (r,s) ∂μ) = primitiveU U (T-s) (h s) := by
    intro s hs
    change (∫ r, (Ici s).indicator (fun r => k (r,s)) r ∂μ) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have he : Ici s ∩ Ioc (0:ℝ) T = Icc s T := by
      ext r
      constructor
      · exact fun hr => ⟨hr.1,hr.2.2⟩
      · exact fun hr => ⟨hr.1,⟨hs.1.trans_le hr.1,hr.2⟩⟩
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        primitiveU]
    have heq := intervalIntegral.integral_comp_add_right (a := s) (b := T) (fun u => U u (h s)) (-s)
    rw [add_neg_cancel, ← sub_eq_add_neg] at heq
    rw [← heq]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.2] at hr
    change U (cutTime T (r-s)) (h s) = _
    rw [hcut ⟨by linarith [hr.1], by linarith [hr.2,hs.1]⟩]
    rfl
  have hel : (fun r => ∫ s, f (r,s) ∂μ) =ᵐ[μ] forcingU U h :=
    (ae_restrict_mem measurableSet_Ioc).mono hleft
  have her : (fun s => ∫ r, f (r,s) ∂μ) =ᵐ[μ] fun s => primitiveU U (T-s) (h s) :=
    (ae_restrict_mem measurableSet_Ioc).mono hright
  refine ⟨hf.integral_prod_right.congr her, hf.integral_prod_left.congr hel, ?_⟩
  rw [MZRaw.prim, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  change (∫ r, forcingU U h r ∂μ) = ∫ s, primitiveU U (T-s) (h s) ∂μ
  rw [← integral_congr_ae hel, ← integral_congr_ae her]
  exact integral_integral_swap hf
theorem dyson_integrated_graph (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (U : ℝ → H →L[ℂ] H) (hU : SemigroupOnPositive U) (hgen : GeneratedBy L U)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (x : H) (w h : ℝ → H) (hh : IntegrableOn h (Ioc 0 T))
    (heq : ∀ t ∈ Icc 0 T, w t = U t x - forcingU U h t) :
    ∀ t ∈ Icc 0 T, (MZRaw.prim w t, w t - x + MZRaw.prim h t) ∈ L.graph := by
  intro t ht
  by_cases hz : t = 0
  · subst t
    have hw : w 0 = x := by
      rw [heq 0 ht,hU.2.1]
      simp [forcingU]
    rw [hw]
    simp only [MZRaw.prim, intervalIntegral.integral_same, sub_self, zero_add]
    exact L.graph.zero_mem
  have ht₀ := lt_of_le_of_ne ht.1 (Ne.symm hz)
  have hht := hh.mono_set (show Ioc (0:ℝ) t ⊆ Ioc 0 T from fun s hs =>
    ⟨hs.1,hs.2.trans ht.2⟩)
  have hbt : ∀ s ∈ Icc (0:ℝ) t, ∀ y, ‖U s y‖ ≤ C * ‖y‖ :=
    fun s hs y => hb s ⟨hs.1,hs.2.trans ht.2⟩ y
  obtain ⟨hJ,hF,hFE⟩ := duhamel_fubini U hU ht₀ hC hbt h hht
  have hInt : IntegrableOn (fun s => U (t-s) (h s)) (Ioc 0 t) := by
    have hc := joint_clamped U hU ht.1 hC hbt
    have hk : AEStronglyMeasurable (fun s => U (cutTime t (t-s)) (h s))
        (volume.restrict (Ioc 0 t)) :=
      hc.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hht.aestronglyMeasurable)
    have hhx : IntegrableOn (fun s => U (cutTime t (t-s)) (h s)) (Ioc 0 t) :=
      (hht.norm.const_mul C).mono' hk (Eventually.of_forall fun s =>
        hbt _ ⟨le_min ht.1 (le_max_right _ _), min_le_left _ _⟩ _)
    apply hhx.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [show cutTime t (t-s) = t-s by
      unfold cutTime
      rw [max_eq_left (sub_nonneg.mpr hs.2), min_eq_right (by linarith [hs.1])]]
  have hGraph := graph_interval_integral L.graph hL ht₀
    (fun s => primitiveU U (t-s) (h s)) (fun s => U (t-s) (h s)-h s)
    hJ (hInt.sub hht) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      ambient_primitive_graph L U hU hgen (h s) (sub_nonneg.mpr hs.2))
  have hpr := ambient_primitive_graph L U hU hgen x ht.1
  have hsub := L.graph.sub_mem hpr hGraph
  change (primitiveU U t x - (∫ s in (0:ℝ)..t, primitiveU U (t-s) (h s)),
    U t x - x - (∫ s in (0:ℝ)..t, U (t-s) (h s) - h s)) ∈ L.graph at hsub
  rw [← hFE, intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hInt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hht)] at hsub
  have hPrim : MZRaw.prim w t = primitiveU U t x - MZRaw.prim (forcingU U h) t := by
    unfold MZRaw.prim primitiveU
    rw [← intervalIntegral.integral_sub
      (((hU.1 x).mono (fun _ hs => hs.1)).intervalIntegrable_of_Icc ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hF)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact heq s ⟨hs.1,hs.2.trans ht.2⟩
  rw [hPrim,heq t ht]
  convert hsub using 2
  change U t x - forcingU U h t - x + MZRaw.prim h t = _
  unfold forcingU MZRaw.prim
  abel
def observedOperator (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  ((1 : H →L[ℂ] H) - K₀.starProjection).toLinearMap.compPMap L

structure DysonMotion (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H) (T : ℝ) (x : H) where
  w : ℝ → H
  h : ℝ → H
  continuous_w : ContinuousOn w (Icc 0 T)
  integrable_h : IntegrableOn h (Ioc 0 T)
  output : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    (w t,h t) ∈ (observedOperator K₀ L).closure.graph
  equation : ∀ t ∈ Icc 0 T, w t = U t x - forcingU U h t

theorem dyson_to_raw (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hPL : (observedOperator K₀ L).IsClosable)
    (U : ℝ → H →L[ℂ] H) (hU : SemigroupOnPositive U) (hgen : GeneratedBy L U)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ C * ‖x‖)
    (x : K₀) (M : DysonMotion K₀ L U T x) :
    ∀ t ∈ Icc 0 T, M.w t ∈ K₀ ∧ ∃ u : L.domain,
      (u : H) = MZRaw.prim M.w t ∧ M.w t = (x : H) + K₀.starProjection (L u) := by
  let P₀ := observedOperator K₀ L
  intro t ht
  have hg := dyson_integrated_graph L hL U hU hgen hT hC hb x M.w M.h M.integrable_h M.equation t ht
  obtain ⟨u, hu, hy⟩ := L.mem_graph_iff.mp hg
  change (u : H) = MZRaw.prim M.w t at hu
  change L u = M.w t - (x:H) + MZRaw.prim M.h t at hy
  have ph : P₀ ⟨u.1,u.2⟩ = L u - K₀.starProjection (L u) := rfl
  have hobs : (MZRaw.prim M.w t, L u - K₀.starProjection (L u)) ∈ P₀.closure.graph := by
    have hh : (u.1, P₀ ⟨u.1,u.2⟩) ∈ P₀.graph := P₀.mem_graph ⟨u.1,u.2⟩
    have hp : (u.1, P₀ ⟨u.1,u.2⟩) ∈ P₀.closure.graph := by
      change (u.1, (observedOperator K₀ L) ⟨u.1,u.2⟩) ∈ (observedOperator K₀ L).closure.graph
      rw [← hPL.graph_closure_eq_closure_graph]
      exact subset_closure hh
    rw [ph] at hp
    rwa [← hu]
  have hie : (MZRaw.prim M.w t, MZRaw.prim M.h t) ∈ P₀.closure.graph := by
    by_cases hz : t = 0
    · subst t
      simp only [MZRaw.prim, intervalIntegral.integral_same]
      exact P₀.closure.graph.zero_mem
    have ht₀ := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hst : Ioc (0:ℝ) t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
    exact graph_interval_integral P₀.closure.graph hPL.closure_isClosed ht₀ M.w M.h
      (M.continuous_w.integrableOn_Icc.mono_set (hst.trans Ioc_subset_Icc_self))
      (M.integrable_h.mono_set hst) (ae_mono (Measure.restrict_mono hst le_rfl) M.output)
  have hsame : L u - K₀.starProjection (L u) = MZRaw.prim M.h t := by
    obtain ⟨v,hv,hv'⟩ := P₀.closure.mem_graph_iff.mp hobs
    obtain ⟨v',hv'',hv'''⟩ := P₀.closure.mem_graph_iff.mp hie
    have he : v = v' := Subtype.ext (hv.trans hv''.symm)
    exact hv'.symm.trans (he ▸ hv''')
  have hf : M.w t = (x : H) + K₀.starProjection (L u) := by
    calc
      M.w t = (x : H) + (L u - MZRaw.prim M.h t) := by rw [hy]; abel
      _ = _ := by rw [← hsame]; abel
  exact ⟨hf ▸ K₀.add_mem x.2 (K₀.starProjection_apply_mem _),u,hu,hf⟩
theorem graph_is_functional (F : H →ₗ.[ℂ] H) {x y z : H} :
    (x,y) ∈ F.graph → (x,z) ∈ F.graph → y = z := by
  intro hy hz
  obtain ⟨u, hu, hy⟩ := F.mem_graph_iff.mp hy
  obtain ⟨v, hv, hz⟩ := F.mem_graph_iff.mp hz
  have e : u = v := Subtype.ext (hu.trans hv.symm)
  exact hy.symm.trans (e ▸ hz)

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
variable {μ : Measure ℝ}

theorem graph_output_unique (F : H →ₗ.[ℂ] H) (W : ℝ → K →L[ℂ] H) {x : K}
    {f g : ℝ → H} (hf : ∀ᵐ t ∂μ, (W t x,f t) ∈ F.graph)
    (hg : ∀ᵐ t ∂μ, (W t x,g t) ∈ F.graph) : f =ᵐ[μ] g := by
  filter_upwards [hf,hg] with t hft hgt
  exact graph_is_functional F hft hgt

def outputLin (F : H →ₗ.[ℂ] H) (W : ℝ → K →L[ℂ] H)
    (Y : K → Lp H 1 μ) (hY : ∀ x, ∀ᵐ t ∂μ, (W t x,Y x t) ∈ F.graph) :
    K →ₗ[ℂ] Lp H 1 μ where
  toFun := Y
  map_add' x y := by
    apply Lp.ext
    refine (graph_output_unique F W (hY (x+y)) ?_).trans (Lp.coeFn_add (Y x) (Y y)).symm
    filter_upwards [hY x,hY y] with t hx hy
    simpa only [map_add] using F.graph.add_mem hx hy
  map_smul' c x := by
    apply Lp.ext
    refine (graph_output_unique F W (hY (c • x)) ?_).trans (Lp.coeFn_smul c (Y x)).symm
    filter_upwards [hY x] with t hx
    simpa only [map_smul] using F.graph.smul_mem c hx

def outputCLM (F : H →ₗ.[ℂ] H) (hF : F.IsClosed) (W : ℝ → K →L[ℂ] H)
    (Y : K → Lp H 1 μ) (hY : ∀ x, ∀ᵐ t ∂μ, (W t x,Y x t) ∈ F.graph) :
    K →L[ℂ] Lp H 1 μ := by
  apply ContinuousLinearMap.ofSeqClosedGraph (g := outputLin F W Y hY)
  intro u x y hx hy
  have hy' : Tendsto (fun n => Y (u n)) atTop (𝓝 y) := hy
  obtain ⟨n,hn,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hy').exists_seq_tendsto_ae
  have he : ∀ᵐ t ∂μ, (W t x,y t) ∈ F.graph := by
    filter_upwards [hpt,ae_all_iff.2 (fun m => hY (u (n m)))] with t ht htG
    have h₁ := (W t).continuous.continuousAt.tendsto.comp (hx.comp hn.tendsto_atTop)
    exact (show IsClosed (F.graph : Set (H × H)) from hF).mem_of_tendsto
      (h₁.prodMk_nhds ht) (Eventually.of_forall htG)
  exact Lp.ext (graph_output_unique F W he (hY x))

theorem output_L1_bound (F : H →ₗ.[ℂ] H) (hF : F.IsClosed) (W : ℝ → K →L[ℂ] H)
    (Y : K → Lp H 1 μ) (hY : ∀ x, ∀ᵐ t ∂μ, (W t x,Y x t) ∈ F.graph) :
    ∃ C ≥ (0:ℝ), ∀ x, ∫ t, ‖Y x t‖ ∂μ ≤ C * ‖x‖ := by
  let G := outputCLM F hF W Y hY
  refine ⟨‖G‖,norm_nonneg G,fun x => ?_⟩
  rw [← L1.norm_eq_integral_norm]
  exact G.le_opNorm x
theorem motionFromDyson {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
    {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H} {T : ℝ} (hT : 0 < T)
    {x : K₀} (M : DysonMotion K₀ L U T x)
    (hRaw : ∀ t ∈ Icc 0 T, M.w t ∈ K₀ ∧ ∃ u : L.domain,
      (u : H) = MZRaw.prim M.w t ∧ M.w t = (x : H) + K₀.starProjection (L u)) :
    ∃ N : MZRaw.RawMotion K₀ L.graph T x, EqOn N.w M.w (Icc 0 T) := by
  let W := fun t => M.w (projIcc 0 T hT.le t)
  have hW : Continuous W := M.continuous_w.restrict.comp continuous_projIcc
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : W t = M.w t :=
    congrArg (fun s : Icc (0:ℝ) T => M.w s.1) (projIcc_of_mem hT.le ht)
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) : MZRaw.prim W t = MZRaw.prim M.w t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact heq s ⟨hs.1,hs.2.trans ht.2⟩
  let v (t : ℝ) (ht : t ∈ Icc 0 T) := (hRaw t ht).2.choose
  let u (t : ℝ) := if ht : t ∈ Icc 0 T then L (v t ht) else 0
  refine ⟨⟨W,u,hW,fun t ht => (heq t ht).symm ▸ (hRaw t ht).1,?_,?_,?_⟩,heq⟩
  · intro t ht
    apply K₀.starProjection_eq_self_iff.mp
    unfold MZRaw.prim
    rw [← K₀.starProjection.intervalIntegral_comp_comm (hW.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hh : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact K₀.starProjection_eq_self_iff.mpr ((heq s hh).symm ▸ (hRaw s hh).1)
  · intro t ht
    rw [hJ t ht, show u t = L (v t ht) from dif_pos ht, ← (hRaw t ht).2.choose_spec.1]
    exact L.mem_graph (v t ht)
  · intro t ht
    rw [heq t ht, show u t = L (v t ht) from dif_pos ht]
    exact (hRaw t ht).2.choose_spec.2

section Local
variable (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection] [CompleteSpace K₀]
variable {L : H →ₗ.[ℂ] H} {T ω : ℝ}
variable (hT : 0 < T)
variable (hd : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2)
variable (M : ∀ x : K₀, MZRaw.RawMotion K₀ L.graph T x)

def localS (t : ℝ) : K₀ →L[ℂ] K₀ :=
  MZRaw.chosenS (graph_is_functional L) hd M hT
    (projIcc (0:ℝ) T hT.le t).2

theorem localS_eval {t : ℝ} (ht : t ∈ Icc 0 T) (x : K₀) :
    ((localS K₀ hT hd M t x : K₀) : H) = (M x).w t := by
  change (M x).w (projIcc 0 T hT.le t).1 = (M x).w t
  exact congrArg (fun s : Icc (0:ℝ) T => (M x).w s.1) (projIcc_of_mem hT.le ht)

theorem localS_zero (x : K₀) : localS K₀ hT hd M 0 x = x :=
  Subtype.ext ((localS_eval K₀ hT hd M ⟨le_rfl,hT.le⟩ x).trans
    (MZRaw.motion_initial (graph_is_functional L) hT.le (M x)))

theorem localS_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ T) (x : K₀) :
    localS K₀ hT hd M a (localS K₀ hT hd M b x) = localS K₀ hT hd M (a+b) x := by
  have ha' : a ∈ Icc 0 T := ⟨ha,by linarith⟩
  have hb' : b ∈ Icc 0 T := ⟨hb,by linarith⟩
  have ht' : a+b ∈ Icc 0 T := ⟨by linarith, ht⟩
  let R := MZRaw.motionRestart hb' (M x)
  let v : K₀ := ⟨(M x).w b,(M x).inK b hb'⟩
  have hv : localS K₀ hT hd M b x = v := Subtype.ext (localS_eval K₀ hT hd M hb' x)
  let N := MZRaw.motionRestrict (show T-b ≤ T by linarith) (M v)
  have hu := MZRaw.motion_unique hd (graph_is_functional L) R N
    (t := a) ⟨ha,by linarith⟩
  apply Subtype.ext
  rw [hv,localS_eval K₀ hT hd M ha',localS_eval K₀ hT hd M ht' x]
  exact hu.symm
include hT hd in
theorem global_primitive_bound (hL : L.IsClosed) :
    ∃ R ≥ (0:ℝ), ∀ t ∈ Icc 0 T, ∀ x, ‖(M x).u t‖ ≤ R * ‖x‖ := by
  let B : ℝ → K₀ →L[ℂ] H := fun t =>
    if ht : t ∈ Icc 0 T then MZRaw.chosenB (graph_is_functional L) hd M hT hL ht else 0
  let S := localS K₀ hT hd M
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) (x : K₀) : B t x = (M x).u t := by
    simp only [B,dif_pos ht]
    rfl
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) (x : K₀) :
      ‖S t x‖ ≤ Real.exp (|ω| * T) * ‖x‖ := by
    change ‖(S t x : H)‖ ≤ _
    rw [localS_eval K₀ hT hd M ht]
    refine (MZRaw.motion_growth hT hd (graph_is_functional L) (M x) ht).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  have hBsplit a h (ha : 0 ≤ a) (hh : 0 ≤ h) (h₁ : a+h ≤ T) (x : K₀) :
      B h x = B (a+h) x - B a (S h x) := by
    have ha' : a ∈ Icc 0 T := ⟨ha,by linarith⟩
    have hh' : h ∈ Icc 0 T := ⟨hh,by linarith⟩
    have h₁' : a+h ∈ Icc 0 T := ⟨by linarith,h₁⟩
    have he : S h x = ⟨(M x).w h,(M x).inK h hh'⟩ :=
      Subtype.ext (localS_eval K₀ hT hd M hh' x)
    rw [hB _ hh',hB _ h₁',hB _ ha',he,
      ← MZRaw.chosen_restart (graph_is_functional L) hd M hh' ⟨ha, by linarith⟩ x]
    abel
  obtain ⟨d,hd₁,R,hR,hsmall⟩ := MZRaw.raw_localBound L.graph hL (graph_is_functional L)
    hT (fun t x => MZRaw.prim (M x).w t) (fun t x => S t x) B
    (fun x t _ => (MZRaw.prim_der (M x).continuous_w t).continuousAt.continuousWithinAt)
    (fun t ht x => by rw [hB _ ht]; exact (M x).rawGraph t ht)
    hBsplit (Real.exp_pos _).le hs
  let C := Real.exp (|ω| * T)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hstep : ∀ n : ℕ, ∃ A ≥ (0:ℝ), ∀ t ∈ Icc 0 T, t ≤ n*d →
      ∀ x, ‖B t x‖ ≤ A * ‖x‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨R,hR,fun t ht htn x => hsmall t ⟨ht.1,?_⟩ x⟩
      norm_num at htn
      exact htn.trans hd₁.1.le
    | succ n ih =>
      obtain ⟨A,hA,hA'⟩ := ih
      refine ⟨R+A*C,add_nonneg hR (mul_nonneg hA hC),?_⟩
      intro t ht hn x
      by_cases htd : t ≤ d
      · exact (hsmall t ⟨ht.1,htd⟩ x).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hA hC)) (norm_nonneg _))
      · let a := t-d
        have ha : a ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2,hd₁.1]⟩
        have hsum : a+d = t := by dsimp [a]; ring
        have hab := hBsplit a d ha.1 hd₁.1.le (hsum ▸ ht.2) x
        rw [hsum] at hab
        have hbe : B t x = B d x + B a (S d x) := by rw [hab]; abel
        have hna : a ≤ n*d := by push_cast at hn; dsimp [a]; linarith
        calc
          ‖B t x‖ ≤ ‖B d x‖ + ‖B a (S d x)‖ := by rw [hbe]; exact norm_add_le _ _
          _ ≤ R * ‖x‖ + A * (C * ‖x‖) := add_le_add (hsmall d ⟨hd₁.1.le,le_rfl⟩ x)
            ((hA' a ha hna _).trans
              (mul_le_mul_of_nonneg_left (hs d ⟨hd₁.1.le,hd₁.2⟩ x) hA))
          _ = _ := by ring
  obtain ⟨n,hn⟩ := exists_nat_ge (T/d)
  have hn' := (div_le_iff₀ hd₁.1).mp hn
  obtain ⟨A,hA,hA'⟩ := hstep n
  exact ⟨A,hA,fun t ht x => (hB t ht x) ▸ hA' t ht (ht.2.trans hn') x⟩

theorem original_domain_orbit (hL : L.IsClosed)
    (y : L.domain) (hy : (y:H) ∈ K₀) :
    ∀ t ∈ Icc 0 T, ∃ v : L.domain,
      (v : H) = localS K₀ hT hd M t ⟨y.1,hy⟩ := by
  let z : K₀ := ⟨K₀.starProjection (L y), K₀.starProjection_apply_mem _⟩
  let N := M z
  let w := fun t => (y : H) + MZRaw.prim N.w t
  have hp : Continuous (MZRaw.prim N.w) := continuous_iff_continuousAt.mpr
    fun t => (MZRaw.prim_der N.continuous_w t).continuousAt
  have hw : Continuous w := continuous_const.add hp
  have hwK (t : ℝ) (ht : t ∈ Icc 0 T) : w t ∈ K₀ := K₀.add_mem hy (N.primK t ht)
  obtain ⟨R,hR,hR'⟩ := global_primitive_bound K₀ hT hd M hL
  have hIntGraph (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ v, (MZRaw.prim w t,v) ∈ L.graph ∧ K₀.starProjection v = w t-y.1 := by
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
        ((f s).1,r) ∈ L.graph ∧ K₀.starProjection r = (f s).2 := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
      refine ⟨N.u s,hR' s hsT z,N.rawGraph s hsT,?_⟩
      change K₀.starProjection (N.u s) = N.w s - (z : H)
      rw [N.equation s hsT]
      abel
    obtain ⟨v,hv,hvQ⟩ := MZRaw.projectedGraph_integral L.graph hL K₀.starProjection _ t htpos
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
    have hJ : MZRaw.prim w t = t • (y : H) + V := by
      unfold MZRaw.prim
      rw [show w = fun t => (y : H) + MZRaw.prim N.w t from rfl,
        intervalIntegral.integral_add intervalIntegrable_const (hp.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero]
      rfl
    refine ⟨t • L y + v, ?_, ?_⟩
    · rw [hJ,← hA]
      exact (L.graph.restrictScalars ℝ).add_mem
        ((L.graph.restrictScalars ℝ).smul_mem t (L.mem_graph y)) hv
    · rw [map_add, show K₀.starProjection (t • L y) = t • (z : H) from
        (K₀.starProjection.restrictScalars ℝ).map_smul t (L y),hvQ,hB]
      change t • (z : H) + (MZRaw.prim N.w t - t • (z : H)) =
        (y : H) + MZRaw.prim N.w t - (y : H)
      abel
  let u (t : ℝ) := if ht : t ∈ Icc 0 T then (hIntGraph t ht).choose else 0
  let O : MZRaw.RawMotion K₀ L.graph T (y : H) := by
    refine ⟨w,u,hw,hwK,?_,?_,?_⟩
    · intro t ht
      apply K₀.starProjection_eq_self_iff.mp
      unfold MZRaw.prim
      rw [← K₀.starProjection.intervalIntegral_comp_comm (hw.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact K₀.starProjection_eq_self_iff.mpr (hwK s ⟨hs.1,hs.2.trans ht.2⟩)
    · intro t ht
      rw [show u t = (hIntGraph t ht).choose from dif_pos ht]
      exact (hIntGraph t ht).choose_spec.1
    · intro t ht
      rw [show u t = (hIntGraph t ht).choose from dif_pos ht,(hIntGraph t ht).choose_spec.2]
      abel
  intro t ht
  have he : w t = (M (⟨y.1,hy⟩ : K₀)).w t := MZRaw.motion_unique hd
    (graph_is_functional L) O (M ⟨y.1,hy⟩) ht
  have hgraph : (w t,L y + N.u t) ∈ L.graph :=
    L.graph.add_mem (L.mem_graph y) (N.rawGraph t ht)
  obtain ⟨v,hv,-⟩ := L.mem_graph_iff.mp hgraph
  exact ⟨v,hv.trans (he.trans (localS_eval K₀ hT hd M ht _).symm)⟩

end Local
theorem actual_generator_shift_dissipative (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hU : SemigroupOnPositive U) (hgen : GeneratedBy L U)
    {T ω : ℝ} (hT : 0 < T)
    (hUbound : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (ω*t) * ‖x‖)
    (y : L.domain) : (inner ℂ (y : H) (L y)).re ≤ ω * ‖(y : H)‖^2 := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let a := (y : H)
  let k := (inner ℂ a (L y)).re
  have hder := (hgen a (L y)).mp (L.mem_graph y)
  have ha := hder.hasFDerivWithinAt.norm_sq.hasDerivWithinAt
  have ha' : HasDerivWithinAt (fun t => ‖U t a‖^2) (2*k) (Ici 0) 0 := by
    simpa [k,hU.2.1,InnerProductSpace.rclikeToReal] using ha
  let e := fun t : ℝ => Real.exp (2*ω*t) * ‖a‖^2
  have he : HasDerivAt e (2*ω * ‖a‖^2) 0 := by
    simpa [e] using (((hasDerivAt_id (0:ℝ)).const_mul (2*ω)).exp.mul_const (‖a‖^2))
  let g := fun t : ℝ => e t - ‖U t a‖^2
  have hg : HasDerivWithinAt g (2*ω*‖a‖^2-2*k) (Ici 0) 0 :=
    he.hasDerivWithinAt.sub ha'
  have hD : Ici (0:ℝ) \ {(0:ℝ)} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne,ne_comm]
  have hgg := hasDerivWithinAt_iff_tendsto_slope.mp hg
  rw [hD] at hgg
  have hs : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 ≤ slope g 0 t := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds hT)]
      with t ht htT
    have ht' : 0 < t := ht
    have hct : t ∈ Icc 0 T := ⟨ht'.le,le_of_lt htT⟩
    have hsq : ‖U t a‖^2 ≤ e t := by
      have h₁ := hUbound t hct a
      have heq : (Real.exp (ω*t) * ‖a‖)^2 = e t := by
        rw [mul_pow, ← Real.exp_nat_mul]
        simp [e,mul_assoc]
      rw [← heq]
      gcongr
    have h0 : g 0 = 0 := by simp [g,e,hU.2.1]
    rw [slope_def_module,sub_zero,h0,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr hsq)
  have hh := ge_of_tendsto hgg hs
  linarith

/-- Theorem 1's all-hidden-data necessity for Dyson solvability, including
the original-domain (R.1) and the literal finite-time PL bound (R.2). -/
theorem theorem1_dyson_necessity
    (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection] (hK : IsClosed (K₀ : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hPL : (observedOperator K₀ L).IsClosable)
    (U : ℝ → H →L[ℂ] H) (hU : SemigroupOnPositive U) (hgen : GeneratedBy L U)
    {T ω : ℝ} (hT : 0 < T)
    (hUbound : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (ω*t) * ‖x‖)
    (he : ∀ x : K₀, Nonempty (DysonMotion K₀ L U T x)) :
    (∀ lam > ω, ∀ z : K₀, ∃ a : L.domain, (a : H) ∈ K₀ ∧
      lam • (a : H) - K₀.starProjection (L a) = (z : H)) ∧
    ∃ S : ℝ → K₀ →L[ℂ] K₀,
      (∀ x, S 0 x = x) ∧
      (∀ a b, 0 ≤ a → 0 ≤ b → a+b ≤ T → ∀ x, S a (S b x) = S (a+b) x) ∧
      (∀ x : K₀, ∀ t ∈ Icc 0 T, ∃ v : L.domain,
        (v : H) = MZRaw.prim (fun s => (S s x : H)) t ∧
        (S t x : H) = (x : H) + K₀.starProjection (L v)) ∧
      ∃ Cₜ ≥ (0:ℝ), ∀ y : L.domain, ∀ hy : (y : H) ∈ K₀, ∃ g : ℝ → H,
        IntegrableOn g (Ioc 0 T) ∧
        (∀ t ∈ Icc 0 T, ∃ v : L.domain, (v : H) = (S t ⟨y.1,hy⟩ : H) ∧
          g t = observedOperator K₀ L ⟨v.1,v.2⟩) ∧
        (∫ t in (0:ℝ)..T, ‖g t‖) ≤ Cₜ * ‖(y : H)‖ := by
  classical
  letI : CompleteSpace K₀ := hK.completeSpace_coe
  let M := fun x : K₀ => Classical.choice (he x)
  have hd := actual_generator_shift_dissipative L U hU hgen hT hUbound
  have hB : ∀ t ∈ Icc 0 T, ∀ x, ‖U t x‖ ≤ Real.exp (|ω| * T) * ‖x‖ := by
    intro t ht x
    refine (hUbound t ht x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  have hRaw x := dyson_to_raw K₀ L hL hPL U hU hgen hT (Real.exp_pos _).le hB x (M x)
  have hex (x : K₀) : ∃ w : ℝ → H, ContinuousOn w (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, w t ∈ K₀ ∧ ∃ u : L.domain,
        (u : H) = MZRaw.prim w t ∧ w t = (x : H) + K₀.starProjection (L u) :=
    ⟨(M x).w,(M x).continuous_w,hRaw x⟩
  refine ⟨fun lam hlam z => MZRaw.theorem1_raw_range_necessity K₀ hK L hL hT hd hex hlam z,?_⟩
  have hdG : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2 := by
    intro a b h
    obtain ⟨u, hu, hb⟩ := L.mem_graph_iff.mp h
    simpa only [hu,hb] using hd u
  let O := fun x : K₀ => (motionFromDyson hT (M x) (hRaw x)).choose
  have hO (x : K₀) : EqOn (O x).w (M x).w (Icc 0 T) :=
    (motionFromDyson hT (M x) (hRaw x)).choose_spec
  let S := localS K₀ hT hdG O
  have hw (x : K₀) (t : ℝ) (ht : t ∈ Icc 0 T) : (S t x : H) = (M x).w t :=
    (localS_eval K₀ hT hdG O ht x).trans (hO x ht)
  refine ⟨S,localS_zero K₀ hT hdG O,
    fun a b ha hb ht x => localS_mul K₀ hT hdG O ha hb ht x,?_,?_⟩
  · intro x t ht
    obtain ⟨v,hv,hv'⟩ := (hRaw x t ht).2
    refine ⟨v,?_,(hw x t ht).trans hv'⟩
    rw [hv]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (hw x s ⟨hs.1,hs.2.trans ht.2⟩).symm
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let G := (observedOperator K₀ L).closure
  let W : ℝ → K₀ →L[ℂ] H := fun t => K₀.subtypeL.comp (S t)
  let Y : K₀ → Lp H 1 μ := fun x =>
    (memLp_one_iff_integrable.mpr (M x).integrable_h).toLp (M x).h
  have hy (x : K₀) : (Y x : ℝ → H) =ᵐ[μ] (M x).h :=
    MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (M x).integrable_h)
  have hYG (x : K₀) : ∀ᵐ t ∂μ, (W t x,Y x t) ∈ G.graph := by
    filter_upwards [(M x).output,hy x,ae_restrict_mem measurableSet_Ioc] with t hgraph heq ht
    change ((S t x : H),Y x t) ∈ G.graph
    rw [hw x t (Ioc_subset_Icc_self ht),heq]
    exact hgraph
  obtain ⟨C,hC,hCb⟩ := output_L1_bound G hPL.closure_isClosed W Y hYG
  refine ⟨C,hC,?_⟩
  intro y hyK
  let x : K₀ := ⟨y.1,hyK⟩
  have hDom (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ v : L.domain, (v : H) = (S t x : H) :=
    original_domain_orbit K₀ hT hdG O hL y hyK t ht
  let v (t : ℝ) (ht : t ∈ Icc 0 T) := (hDom t ht).choose
  let g (t : ℝ) := if ht : t ∈ Icc 0 T then observedOperator K₀ L
    ⟨(v t ht).1,(v t ht).2⟩ else 0
  have g_spec (t : ℝ) (ht : t ∈ Icc 0 T) : g t =
      observedOperator K₀ L ⟨(v t ht).1,(v t ht).2⟩ := by
    unfold g
    rw [dif_pos ht]
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : (W t x,g t) ∈ (observedOperator K₀ L).graph := by
    have hh := (observedOperator K₀ L).mem_graph ⟨(v t ht).1,(v t ht).2⟩
    change ((v t ht).1, observedOperator K₀ L ⟨(v t ht).1,(v t ht).2⟩) ∈
      (observedOperator K₀ L).graph at hh
    have heq : (v t ht).1 = W t x := (hDom t ht).choose_spec
    rw [g_spec t ht, ← heq]
    exact hh
  have hgG : ∀ᵐ t ∂μ, (W t x,g t) ∈ G.graph := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (W t x,g t) ∈ (observedOperator K₀ L).closure.graph
    rw [← hPL.graph_closure_eq_closure_graph]
    exact subset_closure (hg t (Ioc_subset_Icc_self ht))
  have hgy := graph_output_unique G W hgG (hYG x)
  have hgM := hgy.trans (hy x)
  refine ⟨g,(M x).integrable_h.congr hgM.symm,?_ ,?_⟩
  · intro t ht
    exact ⟨v t ht,(hDom t ht).choose_spec,g_spec t ht⟩
  · rw [intervalIntegral.integral_of_le hT.le]
    exact (integral_congr_ae (hgy.fun_comp norm)).trans_le (hCb x)

end MZRawDyson
