import MZUnrestrictedRecoveryWitness

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem primitive_graph_on_window_unique
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖)
    (T : ℝ) (hT : 0<T) (F X Y : ℝ→H) (hx : Continuous X) (hy : Continuous Y)
    (hX : ∀ t∈Icc 0 T, InGeneratorGraph U (MZRaw.prim X t) (X t+F t))
    (hY : ∀ t∈Icc 0 T, InGeneratorGraph U (MZRaw.prim Y t) (Y t+F t)) :
    ∀ t∈Icc 0 T,X t=Y t := by
  let Z := X-Y
  have hz (s) (hs : s∈Icc 0 T) : InGeneratorGraph U (MZRaw.prim Z s) (Z s-s • (0:H)) := by
    rw [smul_zero,sub_zero]
    have he := generatorGraph_sub_smul U (hX s hs) (hY s hs) (1:ℝ)
    rw [one_smul,one_smul,←feedback_primitive_sub_loc X Y hx.locallyIntegrable hy.locallyIntegrable] at he
    change InGeneratorGraph U (MZRaw.prim Z s) (X s+F s-(Y s+F s)) at he
    convert he using 1
    change X s-Y s = _
    abel
  intro t ht
  have he := observed_primitive_Cauchy_unique U hU.1 hc hU.2.2 hU.2.1
    (0:H) Z (hx.sub hy) T hT hz t ht
  have hz' : feedbackOrbit U (0:H)=0 := funext fun s => (U (max s 0)).map_zero
  rw [hz'] at he
  exact sub_eq_zero.mp (he.trans intervalIntegral.integral_zero)

theorem actual_recovery_estimate
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖)
    (hPL : (datumObservedOperator L (J K)).IsClosable)
    (T : ℝ) (hT : 0<T) (g : K) (h : ℝ→(Kᗮ : Type _))
    (M : DatumDysonMotion L (J K) U T (g:H) h) :
    ∃ (Fdbk : ClosedFeedbackFamily U (J K) T (g:H)) (S : Friction → ℝ → K →L[ℂ] K) (v : ℝ→H)
      (k : HorizonL2 (Kᗮ : Type _) T),
      (∀ a,∀ t≥0,Fdbk.q a t=(S a t g:H)) ∧
      (∀ a, MZRawDyson.SemigroupOnPositive (S a)) ∧
      (∀ a,∀ t≥0,∀ x,‖S a t x‖≤‖x‖) ∧ Continuous v ∧ v 0=(g:H) ∧
      (∀ t∈Icc 0 T,v t=M.w t) ∧
      ((k : ℝ→(Kᗮ : Type _))=ᵐ[HorizonMeasure T] MZRaw.prim h) ∧
      ∀ a t, t∈Icc 0 T →
        ‖MZRaw.prim (fun s=>(S a s g:H)) t-MZRaw.prim v t‖≤‖k‖/Real.sqrt (2*a.1) := by
  let h' := (Ioc 0 T).indicator h
  have hh' : LocallyIntegrable h' volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr M.integrable_h).locallyIntegrable
  have he' : h'=ᵐ[HorizonMeasure T] h := indicator_ae_eq_restrict measurableSet_Ioc
  let M' := M.ae_replace he'
  let k := datumPrimitiveL2 T h' hh'
  let v := fun t=>M.w (MZRawDyson.cutTime T t)
  have hV : Continuous v := M.continuous_w.comp_continuous (observed_cutTime_continuous T)
    (observed_cutTime_mem T hT.le)
  have hVeq (t) (ht : t∈Icc 0 T) : v t=M.w t := by simp [v,observed_cutTime_eq T t ht]
  have hv0 : v 0=(g:H) := by
    have h0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT.le⟩
    rw [hVeq 0 h0,M.equation 0 h0,hU.2.1]
    simp [MZRawDyson.forcingU]
  have hLd := actual_feedback_dissipative L U hgen hU hc
  have hL : L.IsClosed := by
    obtain ⟨V,hV⟩ := MZResidue.unrestricted_original_lift U L hU hgen hc 1 (by norm_num)
    have hs : Function.Surjective (MZYosida.shift L 1) := by
      intro y
      obtain ⟨x,hx,hLx⟩ := L.mem_graph_iff.mp (hV y)
      refine ⟨x,?_⟩
      rw [MZYosida.shift_apply,hx,hLx]
      change (1:ℂ) • V y-((1:ℂ) • V y-y)=y
      exact sub_sub_cancel _ _
    exact MZYosida.graph_closed_of_range L hLd (by norm_num) hs
  have hg := J_adj_on_K K g
  obtain ⟨A,S,hS,hcS,hq⟩ := closedFeedbackOrbitFamily_exists K L U hgen hU hc T g
  refine ⟨A,S,v,k,hq,hS,hcS,hV,hv0,hVeq,?_,?_⟩
  · exact (datumPrimitiveL2_ae T h' hh').trans (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact feedback_primitive_congr_window he' ⟨hs.1.le,hs.2⟩)
  · intro a t ht
    have hk := (datumDyson_iff_range L (J K) hL hPL U hU hc hgen T hT (g:H) hg h' hh' A a).mp ⟨M'⟩
    obtain ⟨hW,_,hWG⟩ := closedFeedbackFamily.explicit_integrated_hidden_of_range hU.1 hc hU.2.2 hU.2.1 A a k hk
    obtain ⟨hV',_,hVG⟩ := M'.explicit_integrated_hidden hL hPL hU hc hgen hT hg hh'
    let F := fun s=> -(s • (g:H))+J K (MZRaw.prim (MZRaw.prim h') s)
    let W := fun s=>MZRaw.prim (A.q a) s+A.C a (-k) s
    let V := MZRaw.prim v
    have hW' (s) (hs : s∈Icc 0 T) : InGeneratorGraph U (MZRaw.prim W s) (W s+F s) := by
      have hh := hWG s hs
      rw [datumPrimitiveL2_integrates T h' hh' s hs] at hh
      simpa only [F,W,sub_eq_add_neg,add_assoc] using hh
    have hV'' (s) (hs : s∈Icc 0 T) : InGeneratorGraph U (MZRaw.prim V s) (V s+F s) := by
      simpa only [F,V,v,sub_eq_add_neg,add_assoc] using hVG s hs
    have hEq := primitive_graph_on_window_unique U hU hc T hT F W V hW hV' hW' hV'' t ht
    have hprim : MZRaw.prim (fun s=>(S a s g:H)) t=MZRaw.prim (A.q a) t := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (hq a s hs.1).symm
    rw [hprim]
    change ‖MZRaw.prim (A.q a) t-V t‖≤_
    rw [←hEq]
    change ‖MZRaw.prim (A.q a) t-(MZRaw.prim (A.q a) t+A.C a (-k) t)‖≤_
    rw [show MZRaw.prim (A.q a) t-(MZRaw.prim (A.q a) t+A.C a (-k) t)= -(A.C a (-k) t) by abel,norm_neg]
    exact ((A.C a (-k)).norm_coe_le_norm t).trans (by
      simpa [div_eq_mul_inv,mul_comm] using A.boundC a (-k))

#print axioms actual_recovery_estimate
end MZFeedbackUnrestricted
