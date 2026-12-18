import MZSingleDatumHeadline

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

def datumFriction (x : ℝ) : Friction :=
  if h : 0<x then ⟨x,h⟩ else ⟨1,by norm_num⟩

theorem datumFriction_tendsto : Tendsto (fun x : ℝ => (datumFriction x).1) atTop atTop := by
  refine tendsto_congr' ?_ |>.mpr tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp : 0<x := lt_of_lt_of_le (by norm_num) hx
  simp [datumFriction,hp]

theorem finiteFeedbackFamily.readout_range_iff_strong
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (v : Friction→F2 T)
    (hv : ∀ a b, v a-v b = ((b.1-a.1:ℝ):ℂ) • A.R a (v b))
    (a : Friction) (k : F2 T) :
    v a=A.R a k ↔ Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • v (datumFriction x)) atTop (𝓝 k) := by
  let u := fun x : ℝ=>((datumFriction x).1:ℂ) • v (datumFriction x)
  constructor
  · intro ha
    have hp (b : Friction) := finiteFeedbackFamily.readout_range_propagates hT hc h0 A v hv a b k ha
    simpa only [hp] using finiteFeedbackFamily.tendsto_scaled_resolvent
      hT hU hc hu h0 A k datumFriction_tendsto
  · intro hl
    have hinv : Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp datumFriction_tendsto)
    have hv' : Tendsto (fun x : ℝ=>v (datumFriction x)) atTop (𝓝 0) := by
      have he (x : ℝ) : ((datumFriction x).1:ℂ)⁻¹ • u x = v (datumFriction x) := by
        have hne : ((datumFriction x).1:ℂ)≠0 := by exact_mod_cast (datumFriction x).2.ne'
        change ((datumFriction x).1:ℂ)⁻¹ • (((datumFriction x).1:ℂ) • v (datumFriction x))=_
        rw [smul_smul,inv_mul_cancel₀ hne,one_smul]
      have huu : Tendsto u atTop (𝓝 k) := hl
      have hhh : Tendsto (fun x=>((datumFriction x).1:ℂ)⁻¹ • u x) atTop (𝓝 ((0:ℂ) • k)) := hinv.smul huu
      rw [zero_smul] at hhh
      exact hhh.congr he
    have hcU : Tendsto (fun x : ℝ=>A.R a (u x)) atTop (𝓝 (A.R a k)) :=
      ((A.R a).continuous.tendsto k).comp hl
    have hcV : Tendsto (fun x : ℝ=>A.R a (v (datumFriction x))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,map_zero] using ((A.R a).continuous.tendsto 0).comp hv'
    have hre (x : ℝ) : v a = v (datumFriction x)+A.R a (u x)-
        (a.1:ℂ) • A.R a (v (datumFriction x)) := by
      have he := hv a (datumFriction x)
      push_cast at he
      rw [sub_smul] at he
      change _ = _ + A.R a (((datumFriction x).1:ℂ) • v (datumFriction x)) - _
      rw [map_smul]
      rw [← sub_add_cancel (v a) (v (datumFriction x)),he]
      abel
    have hlim := (hv'.add hcU).sub (hcV.const_smul (a.1:ℂ))
    have hlim' : Tendsto (fun _ : ℝ=>v a) atTop (𝓝 (A.R a k)) := by
      simpa only [← hre,zero_add,smul_zero,sub_zero] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim'

theorem datumPrimitive_injective (T : ℝ) (hT : 0<T) :
    Function.Injective (horizonPrimitive T : F2 T→F2 T) := by
  have hk (v : F2 T) (hv : horizonPrimitive T v=0) : v=0 := by
    let P := primitive (extendHorizon T v)
    have hP : Continuous P := locallyIntegrable_continuous_primitive _
      (feedback_lp_locally_integrable (extendHorizon T v))
    have hPP (t) (ht : t∈Icc 0 T) : primitive P t=0 := by
      rw [← horizonPrimitive_eval T v t ht,hv]
      have hz : primitive (extendHorizon T (0:F2 T)) t=primitive (0:ℝ→E) t :=
        feedback_primitive_eq_on_horizon ht
          ((extendHorizon_ae_local T _).trans (Lp.coeFn_zero E 2 (HorizonMeasure T)))
      rw [hz]
      exact intervalIntegral.integral_zero
    have hV₀ (t) (ht : t∈Ioo 0 T) : P t=0 := by
      have hd : HasDerivAt (primitive P) (P t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hP.intervalIntegrable 0 t) hP.stronglyMeasurable.stronglyMeasurableAtFilter hP.continuousAt
      have hd' : HasDerivAt (fun _ : ℝ=>(0:E)) (P t) t :=
        hd.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact (hPP s (Ioo_subset_Icc_self hs)).symm)
      exact hd'.deriv.symm.trans (hasDerivAt_const t (0:E)).deriv
    have hV : ∀ t∈Icc 0 T, P t=0 := by
      intro t ht
      have hcl : t∈closure (Ioo (0:ℝ) T) := by rwa [closure_Ioo hT.ne]
      have hs : Ioo (0:ℝ) T ⊆ P ⁻¹' ({0}:Set E) := by
        intro s hm
        exact hV₀ s hm
      exact (isClosed_singleton.preimage hP).closure_subset (closure_mono hs hcl)
    have hZ := feedback_primitive_zero_ae_finite (extendHorizon T v)
      (feedback_lp_locally_integrable _) T hT hV
    exact Lp.ext ((extendHorizon_ae_local T v).symm.trans
      (hZ.trans (Lp.coeFn_zero E 2 (HorizonMeasure T)).symm))
  intro x y h
  have hxy : horizonPrimitiveCLM T (x-y)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (hk (x-y) hxy)

set_option maxHeartbeats 1300000 in
theorem datumDyson_iff_strong_and_range
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (h : ℝ→E) (hh : LocallyIntegrable h volume)
    (A : FiniteFeedbackFamily U J T g) (a : Friction) :
    (Nonempty (DatumDysonMotion L J U T g h) ↔ horizonPrimitive T (A.r a)=A.R a (datumPrimitiveL2 T h hh)) ∧
    (horizonPrimitive T (A.r a)=A.R a (datumPrimitiveL2 T h hh) ↔
      Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • horizonPrimitive T (A.r (datumFriction x))) atTop
        (𝓝 (datumPrimitiveL2 T h hh))) := by
  exact ⟨datumDyson_iff_range L J hL hPL U hU hc hgen T hT g hg h hh A a,
    finiteFeedbackFamily.readout_range_iff_strong hT hU.1 hc hU.2.2 hU.2.1 A _
      (finiteFeedbackFamily.primitive_initial_resolvent_identity hT hU.1 hc hU.2.2 hU.2.1 A)
      a (datumPrimitiveL2 T h hh)⟩

#print axioms datumDyson_iff_strong_and_range
end MZResidue
