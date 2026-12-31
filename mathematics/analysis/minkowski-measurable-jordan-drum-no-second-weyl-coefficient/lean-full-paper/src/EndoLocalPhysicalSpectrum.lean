import EndoMassTrialCut
import EndoClosedLocalForm
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def endoWindowMass (a b : ℝ) (W : Set (ℝ×ℝ)) :
    endoPhysicalWindowForm a b W→L[ℝ] EndoRectL2 a b :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoPhysicalWindowForm a b W).subtypeL)

def endoWindowGrad (a b : ℝ) (W : Set (ℝ×ℝ)) :
    endoPhysicalWindowForm a b W→L[ℝ] EndoRectGrad a b :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoPhysicalWindowForm a b W).subtypeL)

instance {a b : ℝ} (ha : 0<a) (hb : 0<b) (W : Set (ℝ×ℝ)) :
    CompleteSpace (endoPhysicalWindowForm a b W) :=
  (endo_physical_window_closed ha hb W).completeSpace_coe

theorem endo_window_form_mass_injective {a b : ℝ} (ha : 0<a) (hb : 0<b) (W : Set (ℝ×ℝ)) :
    Function.Injective (endoWindowMass a b W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨v,hv⟩:=u.property
  have hh : endoRectMassMap a b v.val.val=0 := by
    change (u.val).fst=0 at hu
    have h := congrArg (fun z : EndoRectPhysical a b=>z.fst) hv
    change endoRectMassMap a b v.val.val=u.val.fst at h
    exact h.trans hu
  have H := endo_rect_graph_mass_zero ha hb v.val hh
  apply Subtype.ext
  rw [←hv]
  change endoH1Physical a b v.val=0
  rw [H,map_zero]

theorem endo_window_form_mass_compact {a b : ℝ} (ha : 0<a) (hb : 0<b) (W : Set (ℝ×ℝ)) :
    EndoSequentialCompactLinear (E:=endoPhysicalWindowForm a b W) (F:=EndoRectL2 a b) (endoWindowMass a b W) := by
  intro u h
  obtain ⟨M,hM⟩:=h
  have H (n : ℕ) := (u n).property
  choose v hv using H
  have hNorm (n : ℕ) : ‖(v n).val‖≤(endoPhysicalGraphConstant a b : ℝ)*M := by
    have H := endo_physical_graph_bound ha hb (v n).val
    have hV : endoH1Physical a b (v n).val=(u n).val := hv n
    rw [hV] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hM n) (by positivity))
  -- Bind the lifted mass to the actual selected preimage.
  obtain ⟨w,φ,hφ,hL⟩:=endo_rect_mass_subsequence ha hb (fun n=>(v n).val) ⟨_,hNorm⟩
  refine ⟨w,φ,hφ,?_⟩
  have HE : (endoWindowMass a b W ∘ u ∘ φ)=(fun n=>endoRectMassMap a b (v (φ n)).val.val) := by
    funext n
    exact (congrArg (fun z : EndoRectPhysical a b=>z.fst) (hv (φ n))).symm
  rw [HE]
  exact hL

theorem endo_window_form_norm_identity {a b : ℝ} (W : Set (ℝ×ℝ)) (u : endoPhysicalWindowForm a b W) :
    ‖u‖^2=‖endoWindowMass a b W u‖^2+‖endoWindowGrad a b W u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq (endoWindowMass a b W u),
    ←real_inner_self_eq_norm_sq (endoWindowGrad a b W u)]
  rfl

theorem endo_window_trial_iff {a b : ℝ} {W : Set (ℝ×ℝ)} (hW : MeasurableSet W) (E : ℝ) (d : ℕ) :
    EndoMassTrial (H:=endoPhysicalWindowForm a b W) (F:=EndoRectL2 a b) (endoWindowMass a b W) E d ↔
      Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E d := by
  constructor
  · rintro ⟨u,hO,hE⟩
    have H (i : Fin d) := (u i).property
    choose v hv using H
    have hMv : (endoH1Mass a b ∘ fun i=>(v i).val)=(endoWindowMass a b W ∘ u) := by
      funext i
      exact congrArg (fun z : EndoRectPhysical a b=>z.fst) (hv i)
    have hTv (i : Fin d) : TraceIn (endoH1Trace a b) W (v i).val := (endo_windowH1_mem hW _).mp (v i).property
    refine ⟨fun i=>(v i).val,?_,hTv,fun c=>?_⟩
    · rwa [hMv]
    · have h := hE c
      rw [endo_window_form_norm_identity] at h
      have hM : ‖endoWindowMass a b W (∑ i,c i • u i)‖^2=∑ i,(c i)^2 := by
        rw [map_sum];simp_rw [map_smul]
        exact endo_ortho_sum_norm hO c
      have hG : endoWindowGrad a b W (∑ i,c i • u i)=endoH1Grad a b (∑ i,c i • (v i).val) := by
        simp only [map_sum,map_smul]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact (congrArg (fun z : EndoRectPhysical a b=>z.snd) (hv i)).symm
      rw [hM,hG] at h
      linarith
  · rintro ⟨u,hO,hT,hE⟩
    let v (i : Fin d) : endoPhysicalWindowForm a b W :=
      ⟨endoH1Physical a b (u i),⟨⟨u i,(endo_windowH1_mem hW _).mpr (hT i)⟩,rfl⟩⟩
    have hMv : (endoWindowMass a b W ∘ v)=(endoH1Mass a b ∘ u) := rfl
    refine ⟨v,?_,fun c=>?_⟩
    · rwa [hMv]
    · rw [endo_window_form_norm_identity]
      have hM : ‖endoWindowMass a b W (∑ i,c i • v i)‖^2=∑ i,(c i)^2 := by
        rw [map_sum];simp_rw [map_smul]
        exact endo_ortho_sum_norm (show Orthonormal ℝ (endoWindowMass a b W ∘ v) from hMv.symm ▸ hO) c
      have hG : endoWindowGrad a b W (∑ i,c i • v i)=endoH1Grad a b (∑ i,c i • u i) := by
        simp only [map_sum,map_smul]
        rfl
      rw [hM,hG]
      linarith [hE c]

theorem endo_local_spectral_cut {a b E : ℝ} (ha : 0<a) (hb : 0<b) (hE : 0≤E)
    {W : Set (ℝ×ℝ)} (hW : MeasurableSet W) :
    letI : CompleteSpace (endoPhysicalWindowForm a b W) := (endo_physical_window_closed ha hb W).completeSpace_coe
    Nonempty (EndoSpectralCut (H:=endoPhysicalWindowForm a b W) (F:=EndoRectL2 a b) (endoWindowMass a b W) (1+E)⁻¹ (endoMixedCount a b E W)) := by
  letI : CompleteSpace (endoPhysicalWindowForm a b W) := (endo_physical_window_closed ha hb W).completeSpace_coe
  apply endo_mass_trial_spectral_cut _ (endo_window_form_mass_injective ha hb W) (endo_window_form_mass_compact ha hb W) hE
  · exact (endo_window_trial_iff hW _ _).mpr ((endo_mixed_count_exact ha hb W _).mp le_rfl)
  · intro H
    have hh := (endo_mixed_count_exact ha hb W _).mpr ((endo_window_trial_iff hW _ _).mp H)
    omega

#print axioms endo_window_form_mass_injective
#print axioms endo_window_form_mass_compact
#print axioms endo_window_trial_iff
#print axioms endo_local_spectral_cut
end EndoConnected
