import MZFeedbackUnrestrictedTheorem
import MZObservedH5FullDraft

open MeasureTheory Set Filter MZResidue
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem feedback_adjoint_isometry_left (J : E →ₗᵢ[ℂ] H) (x : E) :
    J.toContinuousLinearMap.adjoint (J x)=x := by
  let A : E →L[ℂ] H := J.toContinuousLinearMap
  have h : ∀ v, ‖A v‖=‖v‖ := J.norm_map
  have he : A.adjoint.comp A = ContinuousLinearMap.id ℂ E :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).mp h
  exact DFunLike.congr_fun he x

theorem feedback_primitive_CLM {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (L : A →L[ℂ] B)
    (f : ℝ → A) (hf : LocallyIntegrable f volume) (t : ℝ) :
    MZRaw.prim (fun s=>L (f s)) t=L (MZRaw.prim f t) :=
  L.intervalIntegral_comp_comm (locInt_interval _ hf 0 t)

theorem feedback_primitive_add_loc {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (f g : ℝ → A)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (t : ℝ) :
    MZRaw.prim (f+g) t=MZRaw.prim f t+MZRaw.prim g t :=
  intervalIntegral.integral_add (locInt_interval _ hf 0 t) (locInt_interval _ hg 0 t)

theorem feedback_primitive_sub_loc {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (f g : ℝ → A)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (t : ℝ) :
    MZRaw.prim (f-g) t=MZRaw.prim f t-MZRaw.prim g t :=
  intervalIntegral.integral_sub (locInt_interval _ hf 0 t) (locInt_interval _ hg 0 t)

theorem feedback_primitive_const_smul {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (c : ℂ) (f : ℝ → A) (t : ℝ) :
    MZRaw.prim (c • f) t=c • MZRaw.prim f t :=
  intervalIntegral.integral_smul c f

def feedbackOrthogonalProjection (J : E →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H -
    J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint

theorem feedbackOrthogonalProjection_orthogonal (J : E →ₗᵢ[ℂ] H) (v : H) :
    J.toContinuousLinearMap.adjoint (feedbackOrthogonalProjection J v)=0 := by
  change J.toContinuousLinearMap.adjoint
    (v-J (J.toContinuousLinearMap.adjoint v))=0
  rw [map_sub,feedback_adjoint_isometry_left,sub_self]

theorem feedback_primitive_congr_window {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] {r s : ℝ → A} {T t : ℝ}
    (h : r =ᵐ[volume.restrict (Ioc 0 T)] s) (ht : t∈Icc 0 T) :
    MZRaw.prim r t=MZRaw.prim s t := by
  unfold MZRaw.prim
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (h.filter_mono
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)))

theorem primitive_add_observed (J : E →ₗᵢ[ℂ] H) (t : ℝ) (ht : 0≤t)
    (q : ℝ → H) (r : ℝ → E) (hq : Continuous q) (hr : IntegrableOn r (Ioc 0 t)) :
    MZRaw.prim (fun s => q s+J (r s)) t = MZRaw.prim q t+J (MZRaw.prim r t) := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  have hi : IntegrableOn (fun s => j (r s)) (Ioc 0 t) := j.integrable_comp hr
  unfold MZRaw.prim
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  change (∫ s in Ioc 0 t, q s+j (r s)) = _
  rw [integral_add hq.integrableOn_Ioc hi,j.integral_comp_comm hr]
  rfl

set_option maxHeartbeats 1200000 in
theorem feedback_integrated_initial_source_graph
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ)
    {g : H} {q : ℝ → H} {r : ℝ → E} (h : OriginalFeedbackHistory U J ρ g 0 r q)
    (t : ℝ) (ht : 0≤t) :
    InGeneratorGraph U (MZRaw.prim (fun s=>MZRaw.prim q s+J (MZRaw.prim r s)) t)
      (MZRaw.prim q t-t • g+J ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r) t)) := by
  let j := J.toContinuousLinearMap
  let X := fun s=>MZRaw.prim q s+j (MZRaw.prim r s)
  let Y := fun s=>q s-g+j ((ρ:ℂ) • MZRaw.prim r s)
  have hR := locallyIntegrable_continuous_primitive r h.2.2.1
  have hX : Continuous X := (locallyIntegrable_continuous_primitive q h.1.locallyIntegrable).add
    (j.continuous.comp hR)
  have hY : Continuous Y := (h.1.sub continuous_const).add
    (j.continuous.comp (hR.const_smul (ρ:ℂ)))
  have hG (s : ℝ) (hs : s∈Icc 0 t) : InGeneratorGraph U (X s) (Y s) := by
    have he := h.2.2.2.2.2 s hs.1
    rw [primitive_add_observed J s hs.1 q r h.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
        (locInt_interval _ h.2.2.1 0 s))] at he
    change InGeneratorGraph U (MZRaw.prim q s+J (MZRaw.prim r s))
      (q s-g+J ((ρ:ℂ) • MZRaw.prim r s))
    simpa only [show MZRaw.prim (0:ℝ→E) s=0 by simp [MZRaw.prim],sub_zero] using he
  have hOut := generatorGraph_primitive_on_horizon U hU hc hu h0 X Y hX hY t ht hG
  have hE : MZRaw.prim Y t=MZRaw.prim q t-t • g+j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r) t) := by
    have hJ : Continuous (fun s=>j ((ρ:ℂ) • MZRaw.prim r s)) := j.continuous.comp (hR.const_smul _)
    have hQ : Continuous (q-(fun _=>g)) := h.1.sub continuous_const
    change MZRaw.prim ((q-(fun _=>g))+(fun s=>j ((ρ:ℂ) • MZRaw.prim r s))) t=_
    rw [feedback_primitive_add_loc _ _ hQ.locallyIntegrable hJ.locallyIntegrable,
      feedback_primitive_sub_loc _ _ h.1.locallyIntegrable continuous_const.locallyIntegrable,
      feedback_primitive_CLM j _ (hR.const_smul (ρ:ℂ)).locallyIntegrable]
    change MZRaw.prim q t-MZRaw.prim (fun _=>g) t+j (MZRaw.prim ((ρ:ℂ) • MZRaw.prim r) t)=_
    rw [feedback_primitive_const_smul]
    simp [MZRaw.prim,intervalIntegral.integral_const]
  change InGeneratorGraph U (MZRaw.prim X t) (MZRaw.prim Y t) at hOut
  rw [hE] at hOut
  exact hOut

set_option maxHeartbeats 1400000 in
theorem original_feedback_integrated_Duhamel_H5
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (ρ : ℝ) {g : H} {q : ℝ → H} {r : ℝ → E}
    (h : OriginalFeedbackHistory U J ρ g 0 r q) (t : ℝ) (ht : 0≤t) :
    MZRaw.prim (feedbackOrbit U g) t =
      MZRaw.prim (fun s=>q s+J (r s)) t +
        MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • MZRaw.prim r s-r s)) t := by
  let j := J.toContinuousLinearMap
  let X := MZRaw.prim (fun s=>q s+j (r s))
  let f := fun s=>j ((ρ:ℂ) • MZRaw.prim r s-r s)
  let W := MZRawDyson.forcingU U f
  let T := t+1
  let w := fun s=>W (MZRawDyson.cutTime T s)
  let x := X+w
  have hT : 0<T := by dsimp [T]; linarith
  have hrC := locallyIntegrable_continuous_primitive r h.2.2.1
  have hxL : LocallyIntegrable (fun s=>q s+j (r s)) volume :=
    h.1.locallyIntegrable.add (locallyIntegrable_iff.mpr
      (fun K hK => j.integrable_comp (h.2.2.1.integrableOn_isCompact hK)))
  have hXC : Continuous X := locallyIntegrable_continuous_primitive _ hxL
  have hfl : LocallyIntegrable f volume :=
    locallyIntegrable_iff.mpr (fun K hK=>j.integrable_comp
      (((hrC.const_smul (ρ:ℂ)).locallyIntegrable.sub h.2.2.1).integrableOn_isCompact hK))
  have hfI (s : ℝ) (hs : 0≤s) : IntegrableOn f (Ioc 0 s) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp (locInt_interval _ hfl _ _)
  have hwC : Continuous w := (observed_forcing_continuous_on U hU hc T hT.le f (hfI T hT.le)).comp_continuous
    (observed_cutTime_continuous T) (observed_cutTime_mem T hT.le)
  have hw (s : ℝ) (hs : s∈Icc 0 T) : w s=W s := by
    change W (MZRawDyson.cutTime T s)=W s
    rw [observed_cutTime_eq T s hs]
  have hpw (s : ℝ) (hs : s∈Icc 0 T) : MZRaw.prim w s=MZRaw.prim W s := by
    unfold MZRaw.prim
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc 0 s := by simpa only [uIcc_of_le hs.1] using hy
    exact hw y ⟨hy'.1,hy'.2.trans hs.2⟩
  have hGraph (s : ℝ) (hs : s∈Icc 0 T) :
      InGeneratorGraph U (MZRaw.prim x s) (x s-s • g) := by
    have hW' := observed_forcing_integrated_graph U hU hc f s hs.1 (hfI s hs.1)
    have hXin (s : ℝ) (hs : s∈Icc 0 T) :
        InGeneratorGraph U (MZRaw.prim X s) (X s-s • g+MZRaw.prim f s) := by
      have hX' := feedback_integrated_initial_source_graph U J hU.1 hc hU.2.2 hU.2.1 ρ h s hs.1
      have hEq : X s=MZRaw.prim q s+j (MZRaw.prim r s) :=
        primitive_add_observed J s hs.1 q r h.1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (locInt_interval _ h.2.2.1 _ _))
      have hFun : (fun y => MZRaw.prim q y+J (MZRaw.prim r y)) =ᵐ[volume.restrict (Ioc 0 s)] X := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact (primitive_add_observed J y hy.1.le q r h.1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).mp (locInt_interval _ h.2.2.1 _ _))).symm
      have hfunEq : MZRaw.prim (fun y => MZRaw.prim q y+J (MZRaw.prim r y)) s=MZRaw.prim X s :=
        feedback_primitive_congr_window hFun ⟨hs.1,le_rfl⟩
      rw [hfunEq] at hX'
      have hpf' : MZRaw.prim f s=j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r) s-MZRaw.prim r s) := by
        have hl : LocallyIntegrable ((ρ:ℂ) • MZRaw.prim r-r) volume :=
          ((hrC.const_smul (ρ:ℂ)).locallyIntegrable).sub h.2.2.1
        change MZRaw.prim (fun y=>j ((((ρ:ℂ) • MZRaw.prim r)-r) y)) s=_
        rw [feedback_primitive_CLM j _ hl,
          feedback_primitive_sub_loc _ _ (show LocallyIntegrable ((ρ:ℂ) • MZRaw.prim r) volume from
            (hrC.const_smul (ρ:ℂ)).locallyIntegrable) h.2.2.1,feedback_primitive_const_smul]
      rw [hEq,hpf',map_sub]
      convert hX' using 1
      change MZRaw.prim q s+j (MZRaw.prim r s)-s • g+
        (j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r) s)-j (MZRaw.prim r s)) =
        MZRaw.prim q s-s • g+j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r) s)
      abel
    have hg := generatorGraph_add U (hXin s hs) hW'
    rw [show MZRaw.prim x s=MZRaw.prim X s+MZRaw.prim w s from
      feedback_primitive_add_loc _ _ hXC.locallyIntegrable hwC.locallyIntegrable _,
      hpw s hs]
    convert hg using 1
    change X s+w s-s • g = X s-s • g+MZRaw.prim f s+(W s-MZRaw.prim f s)
    rw [hw s hs]
    abel
  have hSol := observed_primitive_Cauchy_unique U hU.1 hc hU.2.2 hU.2.1 g x
    (hXC.add hwC) T hT hGraph t ⟨ht,by dsimp [T]; linarith⟩
  change X t+w t=MZRaw.prim (feedbackOrbit U g) t at hSol
  rw [hw t ⟨ht,by dsimp [T]; linarith⟩] at hSol
  exact hSol.symm

theorem full_observed_H5_from_original_feedback
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (ρ : ℝ) {a b : H} (hab : InGeneratorGraph U a b)
    {q : ℝ → H} {r : ℝ → E}
    (h : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J b) 0 r q)
    (t : ℝ) (ht : 0≤t) :
    U t a = a + MZRaw.prim (feedbackOrbit U (J (J.toContinuousLinearMap.adjoint b))) t +
      MZRaw.prim (fun s=>q s+J (r s)) t +
        MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • MZRaw.prim r s-r s)) t := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let g := feedbackOrthogonalProjection J b
  have hb : b=j (p b)+g := by
    change b=j (p b)+(b-j (p b))
    abel
  have hB : MZRaw.prim (feedbackOrbit U b) t=
      MZRaw.prim (feedbackOrbit U (j (p b))) t+MZRaw.prim (feedbackOrbit U g) t := by
    have he : feedbackOrbit U b=feedbackOrbit U (j (p b))+feedbackOrbit U g := by
      funext s
      change U (max s 0) b=U (max s 0) (j (p b))+U (max s 0) g
      rw [← map_add,←hb]
    rw [he]
    exact feedback_primitive_add_loc _ _ (feedbackOrbit_continuous U hU.1 _).locallyIntegrable
      (feedbackOrbit_continuous U hU.1 _).locallyIntegrable t
  have hA := feedbackOrbit_integrated_graph_value U hU.1 hc hU.2.2 hU.2.1 hab t ht
  change MZRaw.prim (feedbackOrbit U b) t=U (max t 0) a-a at hA
  rw [max_eq_left ht,hB] at hA
  rw [original_feedback_integrated_Duhamel_H5 U J hU hc ρ h t ht] at hA
  change MZRaw.prim (feedbackOrbit U (J (p b))) t+
      (MZRaw.prim (fun s=>q s+J (r s)) t+
        MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • MZRaw.prim r s-r s)) t)=U t a-a at hA
  rw [(sub_eq_iff_eq_add.mp hA.symm)]
  abel

#print axioms full_observed_H5_from_original_feedback

variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "Obs" => (Kᗮ : Type _)
local notation "OF" => Lp Obs 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

theorem original_unrestricted_H5 (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ S : ℝ → K →L[ℂ] K,
      MZRawDyson.SemigroupOnPositive S ∧ (∀ t≥0,∀ g,‖S t g‖≤‖g‖) ∧
      ∀ a b : H, a ∈ Kᗮ → (a,b) ∈ L.graph →
        let g := Q K b
        ∃ q : BC, ∃ r : OF,
          (∀ t≥0,q t=(S t g:H)) ∧ ‖r‖≤‖g‖/Real.sqrt (2*ρ) ∧
          FeedbackRel L (J K) ρ (g:H) 0 q r ∧
          ∀ t≥0,U t a =
            a+MZRawDyson.primitiveU U t (Kᗮ.starProjection b)+
              MZRaw.prim (fun s=>q s+J K (r s)) t+
              MZRawDyson.forcingU U (fun s=>J K ((ρ:ℂ) • MZRaw.prim (r : ℝ → Obs) s-r s)) t := by
  obtain ⟨S,_,_,hS,hcS,_,_,_,hchosen⟩ := original_unrestricted_feedback K L U hgen hU hc ρ hρ
  refine ⟨S,hS,hcS,?_⟩
  intro a b _ hab g
  obtain ⟨q,r,hq,hr,hrel,_⟩ := hchosen g
  refine ⟨q,r,hq,hr,hrel,?_⟩
  have hz : ((0:OF):ℝ → Obs) =ᵐ[volume] 0 := Lp.coeFn_zero Obs 2 volume
  have hh : OriginalFeedbackHistory U (J K) ρ (g:H) 0 r q :=
    (hrel.history hgen).force_primitive_congr locallyIntegrable_zero
      (fun _ _ => intervalIntegral.integral_congr_ae (hz.mono (fun _ hs _=>hs)))
  have hp : J K ((J K).toContinuousLinearMap.adjoint b)=Kᗮ.starProjection b := by
    change ((Kᗮ.subtypeL.adjoint b : Kᗮ) : H)=_
    rw [Submodule.adjoint_subtypeL]
    rfl
  have hg : feedbackOrthogonalProjection (J K) b=(g:H) := by
    change b-J K ((J K).toContinuousLinearMap.adjoint b)=K.starProjection b
    rw [hp,K.starProjection_orthogonal_val]
    abel
  rw [←hg] at hh
  intro t ht
  have hout := full_observed_H5_from_original_feedback U (J K) hU hc ρ
    (show InGeneratorGraph U a b from (hgen _ _).mp hab) hh t ht
  rw [hp] at hout
  have he : MZRaw.prim (feedbackOrbit U (Kᗮ.starProjection b)) t =
      MZRawDyson.primitiveU U t (Kᗮ.starProjection b) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [feedbackOrbit,max_eq_left hs.1]
  rwa [he] at hout

#print axioms original_unrestricted_H5
end MZFeedbackUnrestricted
