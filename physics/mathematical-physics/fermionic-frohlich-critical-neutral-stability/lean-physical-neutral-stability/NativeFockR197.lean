import NativeFockR196
noncomputable section
set_option maxHeartbeats 2400000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem physical_spin_real_inner_sum {q:ℕ}(u v:ComplexSpinTensor ι q):
    inner ℝ u v=∑s:ι→Fin q,(starRingEnd ℂ (u s)*v s).re:=by
  change (inner ℂ u v).re=_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply']
  exact map_sum Complex.reCLM _ _

theorem physical_test_position_overlap_readout {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (hG:ContDiff ℝ SmoothOrder G.value)(X:ι→PhysSpace)(y:PhysSpace):
    sectDensityJoint F.value G.value (X,y)=
      ∑s:ι→Fin q,(∫z:Sector n,starRingEnd ℂ (F.value (X,z) s)*G.value (X,Fin.cons y z) s ∂ν n).re:=by
  unfold sectDensityJoint sectorFieldDensity
  simp_rw [physical_spin_real_inner_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro s _
    exact Complex.reCLM.integral_comp_comm (physical_test_overlap_inner_integrable F G hF hG X s y)
  · intro s _
    exact Complex.reCLM.integrable_comp (physical_test_overlap_inner_integrable F G hF hG X s y)

def physicalTestMomentumCross (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))
    (hF:ContDiff ℝ SmoothOrder F.value)(hG:ContDiff ℝ SmoothOrder G.value)(X:ι→PhysSpace)(a:PhysSpace):ℝ:=
  ∑s:ι→Fin q,(∫k:PhysSpace,starRingEnd ℂ (physicalMomentumCoulombKernel a k)*
        (∫p:Sector n,starRingEnd ℂ (physicalTestMomentumRaw F hF X p s)*
          physicalTestMomentumRaw G hG X (Fin.cons k p) s ∂ν n)).re

/-- Physical Coulomb-field cross contribution in the actual finite-spin
sector is the real part of the standard normalized momentum annihilation
form. The equality is pointwise in every electron configuration. -/
theorem physical_test_spin_cross_momentum {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (hG:ContDiff ℝ SmoothOrder G.value)(X:ι→PhysSpace)(a:PhysSpace):
    (∫y:PhysSpace,physicalCoulombField a y*sectDensityJoint F.value G.value (X,y))=
      physicalTestMomentumCross F G hF hG X a:=by
  let I:=fun (s:ι→Fin q) (y:PhysSpace)=>∫z:Sector n,starRingEnd ℂ (F.value (X,z) s)*G.value (X,Fin.cons y z) s ∂ν n
  let C:=fun s y=>physicalCoulombField a y • I s y
  have hc(s:ι→Fin q):Integrable (C s) volume:=physical_test_overlap_position_integrable F G hF hG X s a
  have hread(y:PhysSpace):physicalCoulombField a y*sectDensityJoint F.value G.value (X,y)=
      ∑s:ι→Fin q,(C s y).re:=by
    rw [physical_test_position_overlap_readout F G hF hG X y,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    unfold C I
    simp [Complex.real_smul]
  simp_rw [hread]
  rw [integral_finset_sum]
  · unfold physicalTestMomentumCross
    apply Finset.sum_congr rfl
    intro s _
    rw [show (∫y:PhysSpace,(C s y).re)=(∫y:PhysSpace,C s y).re from Complex.reCLM.integral_comp_comm (hc s)]
    unfold C I
    rw [physical_test_adjacent_sector_momentum F G hF hG X s a]
  · intro s _
    exact Complex.reCLM.integrable_comp (hc s)

end NeutralFrohlichFock
