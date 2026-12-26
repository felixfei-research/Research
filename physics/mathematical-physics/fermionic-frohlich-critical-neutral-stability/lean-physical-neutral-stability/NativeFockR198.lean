import NativeFockR197
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem physical_adjacent_joint_chart_mp (n:ℕ):
    MeasurePreserving (fun p:(ι→PhysSpace)×(PhysSpace×Sector n)=>(p.1,Fin.cons p.2.1 p.2.2))
      ((particleVolume ι).prod ((volume:Measure PhysSpace).prod (ν n))) (physicalSectorMeasure ι (n+1)):=by
  let e:PhysSpace×Sector n≃ᵐSector (n+1):=(slot (0:Fin (n+1))).symm
  have h:= (MeasurePreserving.id (particleVolume ι)).prod ((slot_mp (0:Fin (n+1))).symm (slot 0))
  change MeasurePreserving (Prod.map id e) _ _ at h
  have he:(fun p:(ι→PhysSpace)×(PhysSpace×Sector n)=>(p.1,Fin.cons p.2.1 p.2.2))=Prod.map id e:=by
    funext p
    congr 1
    change Fin.cons p.2.1 p.2.2=Fin.insertNth (α:=fun _ :Fin (n+1)=>PhysSpace) (0:Fin (n+1)) p.2.1 p.2.2
    rw [Fin.insertNth_zero]
    rfl
  rw [he]
  exact h

def physicalMomentumCrossSlice {q n:ℕ}(f:PhysicalSectorL2 ι q n)(g:PhysicalSectorL2 ι q (n+1))
    (X:ι→PhysSpace)(a:PhysSpace):ℝ:=
  ∑s:ι→Fin q,(∫k:PhysSpace,starRingEnd ℂ (physicalMomentumCoulombKernel a k)*
        (∫p:Sector n,starRingEnd ℂ (f (X,p) s)*g (X,Fin.cons k p) s ∂ν n)).re

/-- Equality with the genuine L² sector Fourier representatives, not only
a choice of raw Fourier-integral representatives of the compact tests. -/
theorem physical_test_cross_actual_Lp_ae {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (hG:ContDiff ℝ SmoothOrder G.value):
    ∀ᵐ X ∂particleVolume ι,∀a:PhysSpace,
      physicalMomentumCrossSlice (physicalSectorSpinMomentumFourier F.graph.1)
        (physicalSectorSpinMomentumFourier G.graph.1) X a=physicalTestMomentumCross F G hF hG X a:=by
  let f:=physicalSectorSpinMomentumFourier F.graph.1
  let g:=physicalSectorSpinMomentumFourier G.graph.1
  have hf:∀ᵐ z ∂(particleVolume ι).prod (ν n),∀s:ι→Fin q,
      f z s=physicalTestMomentumRaw F hF z.1 z.2 s:=physical_test_momentum_raw_ae F hF
  have hg:= (physical_adjacent_joint_chart_mp (ι:=ι) n).quasiMeasurePreserving.ae
      (physical_test_momentum_raw_ae G hG)
  have hg':∀ᵐ z ∂(particleVolume ι).prod ((volume:Measure PhysSpace).prod (ν n)),∀s:ι→Fin q,
      g (z.1,Fin.cons z.2.1 z.2.2) s=physicalTestMomentumRaw G hG z.1 (Fin.cons z.2.1 z.2.2) s:=hg
  filter_upwards [Measure.ae_ae_of_ae_prod hf,Measure.ae_ae_of_ae_prod hg'] with X hX hY
  intro a
  unfold physicalMomentumCrossSlice physicalTestMomentumCross
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hY] with k hk
  congr 1
  apply integral_congr_ae
  filter_upwards [hX,hk] with p hp hq
  rw [hp s,hq s]

def physicalMomentumIntegratedCross {q n:ℕ}(f:PhysicalSectorL2 ι q n)(g:PhysicalSectorL2 ι q (n+1)):ℝ:=
  2*Real.sqrt (n+1)*(∑i:ι,∫X,physicalMomentumCrossSlice f g X (X i) ∂particleVolume ι)

theorem physical_test_cross_actual_integrated {q:ℕ}
    (F:∀n,PhysicalSectorTest ι q n)(hF:∀n,ContDiff ℝ SmoothOrder (F n).value)(n:ℕ):
    integratedSectorCrossField (sectorTestValues F) n=
      physicalMomentumIntegratedCross (physicalSectorSpinMomentumFourier (F n).graph.1)
        (physicalSectorSpinMomentumFourier (F (n+1)).graph.1):=by
  unfold integratedSectorCrossField physicalMomentumIntegratedCross
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [physical_test_cross_actual_Lp_ae (F n) (F (n+1)) (hF n) (hF (n+1))] with X hX
  rw [hX (X i)]
  exact physical_test_spin_cross_momentum (F n) (F (n+1)) (hF n) (hF (n+1)) X (X i)

end NeutralFrohlichFock
