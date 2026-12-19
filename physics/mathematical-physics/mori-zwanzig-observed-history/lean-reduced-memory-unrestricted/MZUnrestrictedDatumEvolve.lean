import MZUnrestrictedDatumMemory

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "Obs" => (Kᗮ : Type _)
local notation "OF" => Lp Obs 2 (volume : Measure ℝ)
local notation "W" => HorizonL2 Obs

theorem memory_observed_evolution
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (T : ℝ) (hT : 0<T)
    (A : ClosedFeedbackFamily U (J K) T (0:H)) (G : Submodule ℂ (W T×W T))
    (hG : ∀ a x y,(x,y)∈G ↔ A.R a ((a.1:ℂ) • x+y)=x)
    (u₀ : Obs) :
    ∃ u d c : W T,
      (u,c-d)∈G ∧
      ((u : ℝ→Obs)=ᵐ[HorizonMeasure T]
        (fun t=>Kᗮ.orthogonalProjection (MZRaw.prim (feedbackOrbit U (u₀:H)) t))) ∧
      ((d : ℝ→Obs)=ᵐ[HorizonMeasure T]
        (fun t=>Kᗮ.orthogonalProjection (U t (u₀:H)))) ∧
      ((c : ℝ→Obs)=ᵐ[HorizonMeasure T] fun _=>u₀) := by
  let a : Friction := ⟨1,by norm_num⟩
  have hLd := actual_feedback_dissipative L U hgen hU hc
  obtain ⟨S,C,R,_,_,_,hForce,hInit⟩ := original_unrestricted_H4 K L U hgen hU hc a.1 a.2
  obtain ⟨q,r,_,_,hrZero,hActual⟩ := hInit (u₀:H)
  have hr0 := hrZero u₀.property
  obtain ⟨⟨d,F,huC,hd,hF,hEq⟩,huD,_⟩ := hActual T hT
  let p := Kᗮ.orthogonalProjection
  let u := fun t=>p (MZRaw.prim (feedbackOrbit U (u₀:H)) t)
  have hp : p (u₀:H)=u₀ := Subtype.ext (Kᗮ.starProjection_mem_subspace_eq_self u₀)
  let y := restrictHorizon T d
  let f := restrictHorizon T (F:OF)
  obtain ⟨uLp,_,huLp⟩ := feedback_continuous_window_Lp u huC T
  obtain ⟨cLp,_,hcLp⟩ := feedback_continuous_window_Lp (fun _=>u₀) continuous_const T
  let x := restrictHorizon T uLp
  let c := restrictHorizon T cLp
  have hx : (x : ℝ→Obs)=ᵐ[HorizonMeasure T] u := (restrictHorizon_ae T _).trans huLp
  have hcon : (c : ℝ→Obs)=ᵐ[HorizonMeasure T] fun _=>u₀ := (restrictHorizon_ae T _).trans hcLp
  have hy : (y : ℝ→Obs)=ᵐ[HorizonMeasure T] d := restrictHorizon_ae T _
  have hf : (f : ℝ→Obs)=ᵐ[HorizonMeasure T] (F:OF) := restrictHorizon_ae T _
  refine ⟨x,y,c,?_,hx,?_,hcon⟩
  · have hinput : f=(a.1:ℂ) • x+(c-y) := by
      apply Lp.ext
      filter_upwards [hf,hF,hx,hcon,hy,Lp.coeFn_add ((a.1:ℂ) • x) (c-y),
        Lp.coeFn_smul (a.1:ℂ) x,Lp.coeFn_sub c y] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      rw [h₁,h₂,h₆,Pi.add_apply,h₇,h₈,Pi.smul_apply,Pi.sub_apply,h₃,h₄,h₅]
      change p (u₀:H)+(a.1:ℂ) • u t-d t=(a.1:ℂ) • u t+(u₀-d t)
      rw [hp]
      abel
    apply (hG a _ _).mpr
    rw [←hinput]
    have hRhist := ((hForce F).history hgen).on_horizon T
    have he : (extendHorizon T f : ℝ→Obs)=ᵐ[HorizonMeasure T] (F:OF) :=
      (extendHorizon_ae_local T _).trans hf
    have hf' := hRhist.ae_congr (lp_locally_integrable _) (lp_locally_integrable _) he
      (extend_restrictHorizon_local T (R F))
    have hsame := closedFeedbackFamily.readout_eq hT hgen hLd (A.zero_init a f) hf'
    rw [hsame]
    apply Lp.ext
    have heq : u=ᵐ[HorizonMeasure T] (R F : ℝ→Obs) := by
      have h0 := Lp.coeFn_zero Obs 2 (volume : Measure ℝ)
      have hp0 : MZRaw.prim (r : ℝ→Obs)=0 := by
        subst r
        funext t
        rw [Pi.zero_apply]
        unfold MZRaw.prim
        calc
          _ = ∫ _ in (0:ℝ)..t,(0:Obs) :=
            intervalIntegral.integral_congr_ae (h0.mono (fun _ h _=>h))
          _ = _ := intervalIntegral.integral_zero
      simpa only [hp0,zero_add] using hEq
    exact ((restrictHorizon_ae T _).trans heq.symm).trans hx.symm
  · have hyI := hy.filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioc_self : Ioo (0:ℝ) T ⊆ Ioc 0 T) le_rfl))
    have he : (y : ℝ→Obs)=ᵐ[(volume : Measure ℝ).restrict (Ioo (0:ℝ) T)]
        (fun t=>p (U t (u₀:H))) := by
      filter_upwards [hyI,(feedback_primitive_derivative_ae _ (lp_locally_integrable d)).filter_mono
        (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioo] with t hyt hdt ht
      have eq : u =ᶠ[𝓝 t] MZRaw.prim (d : ℝ → Obs) :=
        (show ∀ᶠ s in 𝓝 t,s∈Ioo 0 T from Ioo_mem_nhds ht.1 ht.2).mono
           (fun _ hs => hd _ (Ioo_subset_Icc_self hs))
      have hdt' : HasDerivAt (MZRaw.prim (d : ℝ → Obs)) (d t) t := hdt
      have huDt : HasDerivAt u (p (U t (u₀:H))) t := huD t ht.1.le
      exact hyt.trans (hdt'.deriv.symm.trans (eq.deriv_eq.symm.trans huDt.deriv))
    exact he.filter_mono (ae_mono (show HorizonMeasure T ≤ volume.restrict (Ioo (0:ℝ) T) from
      restrict_Ioo_eq_restrict_Ioc.ge))

#print axioms memory_observed_evolution

def shorterHistory {S T : ℝ} (hST : S≤T) (f : W T) : W S :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hST) le_rfl)).toLp f

theorem shorterHistory_ae {S T : ℝ} (hST : S≤T) (f : W T) :
    (shorterHistory K hST f : ℝ→Obs)=ᵐ[HorizonMeasure S] f :=
  MemLp.coeFn_toLp _

theorem actual_reduced_memory_causal_graph
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) {S T : ℝ} (hS : 0<S) (hST : S≤T)
    (A : ClosedFeedbackFamily U (J K) T (0:H)) (B : ClosedFeedbackFamily U (J K) S (0:H))
    (a : Friction) (x y : W T)
    (hxy : (x,y)∈memoryGraph A.R a) :
    (shorterHistory K hST x,shorterHistory K hST y)∈memoryGraph B.R a := by
  have hLd := actual_feedback_dissipative L U hgen hU hc
  let f := (a.1:ℂ) • x+y
  let fₛ := (a.1:ℂ) • shorterHistory K hST x+shorterHistory K hST y
  have hR : A.R a f=x := memoryGraph_mem.mp hxy
  have hμ : HorizonMeasure S ≤ HorizonMeasure T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hST) le_rfl
  have hcF : (fₛ : ℝ→Obs)=ᵐ[HorizonMeasure S] f := by
    filter_upwards [Lp.coeFn_add ((a.1:ℂ) • shorterHistory K hST x) (shorterHistory K hST y),
      Lp.coeFn_smul (a.1:ℂ) (shorterHistory K hST x),
      (Lp.coeFn_add ((a.1:ℂ) • x) y).filter_mono (ae_mono hμ),
      (Lp.coeFn_smul (a.1:ℂ) x).filter_mono (ae_mono hμ),
      shorterHistory_ae K hST x,shorterHistory_ae K hST y] with t p q r s m n
    change fₛ t=f t
    rw [p,r,Pi.add_apply,Pi.add_apply,q,s,Pi.smul_apply,Pi.smul_apply,m,n]
  have hF : (extendHorizon S fₛ : ℝ→Obs)=ᵐ[HorizonMeasure S] (extendHorizon T f : ℝ→Obs) :=
    (extendHorizon_ae_local S _).trans (hcF.trans
      ((extendHorizon_ae_local T _).filter_mono (ae_mono hμ)).symm)
  have hE : (extendHorizon S (shorterHistory K hST x) : ℝ→Obs)=ᵐ[HorizonMeasure S]
      (extendHorizon T (A.R a f) : ℝ→Obs) := by
    rw [hR]
    exact (extendHorizon_ae_local S _).trans ((shorterHistory_ae K hST x).trans
      ((extendHorizon_ae_local T _).filter_mono (ae_mono hμ)).symm)
  obtain ⟨hq,hq0,hr,hf,ho,hist⟩ := A.zero_init a f
  have hA : OriginalFeedbackHistoryOn U (J K) a.1 S 0 (extendHorizon T f) (extendHorizon T (A.R a f)) (A.C a f) :=
    ⟨hq,hq0,hr,hf,ho,fun t ht=>hist t ⟨ht.1,ht.2.trans hST⟩⟩
  have hr := hA.ae_congr (lp_locally_integrable _) (lp_locally_integrable _) hF hE
  exact memoryGraph_mem.mpr ((closedFeedbackFamily.readout_eq hS hgen hLd hr (B.zero_init a fₛ)).symm)

#print axioms actual_reduced_memory_causal_graph
end MZFeedbackUnrestricted
