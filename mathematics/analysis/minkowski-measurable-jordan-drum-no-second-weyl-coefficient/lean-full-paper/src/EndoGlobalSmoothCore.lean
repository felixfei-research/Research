import EndoActualGlobalCompact
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_actual_gradient_cont {f : Plane→ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (actualGradient f) := by
  unfold actualGradient
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp (continuous_pi fun i=>by
    fin_cases i <;> exact endo_rect_actual_partial_cont hf _)

theorem endo_actual_gradient_support {f : Plane→ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (actualGradient f) := by
  apply (hf.fderiv ℝ).mono
  intro z hz
  by_contra H
  have hd : fderiv ℝ f z=0 := Function.notMem_support.mp H
  apply hz
  unfold actualGradient
  rw [hd]
  ext i
  fin_cases i <;> simp

def endoGlobalSmoothJet (f : Plane→ℝ) (hf : ContDiff ℝ ((⊤ : ENat):WithTop ENat) f)
    (hK : HasCompactSupport f) : GradGraph :=
  ((hf.continuous.memLp_of_hasCompactSupport hK).toLp f,
    ((endo_actual_gradient_cont (hf.of_le (by simp))).memLp_of_hasCompactSupport
      (endo_actual_gradient_support hK)).toLp (actualGradient f))

theorem endo_global_smooth_jet_core {Ω : Set Plane} (f : Plane→ℝ)
    (hf : ContDiff ℝ ((⊤ : ENat):WithTop ENat) f) (hK : HasCompactSupport f) (hs : tsupport f⊆Ω) :
    endoGlobalSmoothJet f hf hK∈physicalDirCore Ω :=
  ⟨f,hf,hK,hs,(hf.continuous.memLp_of_hasCompactSupport hK).coeFn_toLp,
    ((endo_actual_gradient_cont (hf.of_le (by simp))).memLp_of_hasCompactSupport (endo_actual_gradient_support hK)).coeFn_toLp⟩

theorem endo_global_smooth_jet_ae (f : Plane→ℝ) (hf : ContDiff ℝ ((⊤ : ENat):WithTop ENat) f)
    (hK : HasCompactSupport f) :
    ((endoGlobalSmoothJet f hf hK).1 : Plane→ℝ)=ᵐ[(volume : Measure Plane)] f ∧
    ((endoGlobalSmoothJet f hf hK).2 : Plane→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume : Measure Plane)] actualGradient f :=
  ⟨(hf.continuous.memLp_of_hasCompactSupport hK).coeFn_toLp,
    ((endo_actual_gradient_cont (hf.of_le (by simp))).memLp_of_hasCompactSupport (endo_actual_gradient_support hK)).coeFn_toLp⟩

#print axioms endo_global_smooth_jet_core
#print axioms endo_global_smooth_jet_ae
end EndoConnected
