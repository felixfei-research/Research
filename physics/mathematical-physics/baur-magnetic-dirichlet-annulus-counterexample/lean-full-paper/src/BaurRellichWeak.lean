import BaurRellichChart
noncomputable section
open Real Set Filter MeasureTheory FermionicCompactness
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurRellichComponent (P:ℂ→L[ℝ] ℝ) (f:ℂ→ℂ) (X:BaurConfig):ℝ := P (f (baurRellichCLE X))
def baurRellichJet (P:ℂ→L[ℝ] ℝ) (f:ℂ→ℂ) (p:PhysicalAxis 1 0) (X:BaurConfig):ℝ :=
  P (fderiv ℝ f (baurRellichCLE X) (baurRellichCLE (FermionicReservoir.latticeCoordinateDirection p.1 p.2)))

theorem baur_rellich_weak (P:ℂ→L[ℝ] ℝ) {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (p:PhysicalAxis 1 0):
    FermionicReservoir.IsWeakDirectionalDerivative (μ:=volume)
      (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (baurRellichComponent P f) (baurRellichJet P f p) := by
  intro φ hφ hφc
  let ψ:ℂ→ℝ:=φ∘baurRellichCLE.symm
  have hφ1:ContDiff ℝ 1 φ:=hφ.of_le (by simp)
  have hψ:ContDiff ℝ 1 ψ:=hφ1.comp baurRellichCLE.symm.contDiff
  have hψc:HasCompactSupport ψ:=hφc.comp_homeomorph baurRellichCLE.symm.toHomeomorph
  let v:=FermionicReservoir.latticeCoordinateDirection p.1 p.2
  let w:=baurRellichCLE v
  have hD (X:BaurConfig):fderiv ℝ ψ (baurRellichCLE X) w=fderiv ℝ φ X v := by
    unfold ψ
    rw [fderiv_comp _ (hφ1.differentiable le_rfl _) baurRellichCLE.symm.differentiableAt]
    rw [ContinuousLinearEquiv.fderiv]
    simp [w,v]
  have h1:(∫ X:BaurConfig, fderiv ℝ φ X v*baurRellichComponent P f X)=
      ∫ z:ℂ,fderiv ℝ ψ z w*P (f z) := by
    rw [←baur_rellich_measure_preserving.integral_comp baurRellichME.measurableEmbedding]
    apply integral_congr_ae
    apply ae_of_all _
    intro X
    change _=fderiv ℝ ψ (baurRellichCLE X) w*P (f (baurRellichCLE X))
    rw [hD]
    rfl
  have h2:(∫ X:BaurConfig,φ X*baurRellichJet P f p X)=
      ∫ z:ℂ,ψ z*P (fderiv ℝ f z w) := by
    rw [←baur_rellich_measure_preserving.integral_comp baurRellichME.measurableEmbedding]
    apply integral_congr_ae
    apply ae_of_all _
    intro X
    change _=ψ (baurRellichCLE X)*P (fderiv ℝ f (baurRellichCLE X) w)
    simp [ψ,baurRellichJet,w,v]
  change (∫ X:BaurConfig,fderiv ℝ φ X v*baurRellichComponent P f X)=-(∫ X:BaurConfig,φ X*baurRellichJet P f p X)
  rw [h1,h2]
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  have H:=actual_lipschitz_compact_projection_weak_IBP f K hK hc (ae_of_all _ (hf.differentiable (by norm_num))) P w ψ hψ hψc
  rw [show (fun z:ℂ=>P (fderiv ℝ f z w)*ψ z)=(fun z=>ψ z*P (fderiv ℝ f z w)) by funext z;ring,
    show (fun z:ℂ=>P (f z)*fderiv ℝ ψ z w)=(fun z=>fderiv ℝ ψ z w*P (f z)) by funext z;ring] at H
  linarith

theorem baur_rellich_component_integral (P:ℂ→L[ℝ] ℝ) (f:ℂ→ℂ):
    (∫ X:BaurConfig,(baurRellichComponent P f X)^2)=∫ z:ℂ,(P (f z))^2 :=
  baur_rellich_measure_preserving.integral_comp baurRellichME.measurableEmbedding (fun z:ℂ=>(P (f z))^2)

theorem baur_rellich_jet_integral (P:ℂ→L[ℝ] ℝ) (f:ℂ→ℂ) (p:PhysicalAxis 1 0):
    (∫ X:BaurConfig,(baurRellichJet P f p X)^2)=
      ∫ z:ℂ,(P (fderiv ℝ f z (baurRellichCLE (FermionicReservoir.latticeCoordinateDirection p.1 p.2))))^2 :=
  baur_rellich_measure_preserving.integral_comp baurRellichME.measurableEmbedding (fun z:ℂ=>(P (fderiv ℝ f z (baurRellichCLE (FermionicReservoir.latticeCoordinateDirection p.1 p.2))))^2)

#print axioms baur_rellich_weak
#print axioms baur_rellich_component_integral
#print axioms baur_rellich_jet_integral
end BaurAnnulus
