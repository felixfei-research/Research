import RobinThinOddOrthogonal
import RobinSecondRayleighActual
import RobinThinWeightApproxData
import RobinWeightedSquareConvergence
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
theorem thin_odd_gap_limit (k : ℕ) {D ε b : ℝ} (hD : 0<D) (hε : 0<ε) (hb : 0≤b)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) (hN : ‖H1Mass _ u‖=1)
    (hu : WeakRobinEigen (thinPhysicalCentered k D ε hD hε) b (robinEigenvalue (thinPhysicalCentered k D ε hD hε) b 0) u)
    (heven : thinReflectH1 k D ε hD hε u=u) :
    let K:=thinPhysicalCentered k D ε hD hε
    let μ:=BulkMeasure K.region.carrier
    let ψ:=H1Mass K.region u
    (robinEigenvalue K b 1-robinEigenvalue K b 0)*(∫ z,(oddCut D (z 0)*ψ z)^2 ∂μ)≤
      ∫ z,(oddCutSlope D (z 0)*ψ z)^2 ∂μ := by
  let K:=thinPhysicalCentered k D ε hD hε
  let μ:=BulkMeasure K.region.carrier
  let ψ:=H1Mass K.region u
  let E:=robinEigenvalue K b 1-robinEigenvalue K b 0
  let A:=thinOddApprox k D ε hD hε
  have hL := weighted_square_tendsto μ ψ (fun n z=>A.f n (z 0)) (fun z=>oddCut D (z 0)) (fun _=>E)
    (fun n=>((A.diff n).continuous.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous).aestronglyMeasurable)
    (A.measurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
    aestronglyMeasurable_const A.nonneg (abs_nonneg E)
    (fun n=>ae_of_all _ fun z=>A.bound n (z 0)) (ae_of_all _ fun z=>A.boundLim (z 0)) (ae_of_all _ fun z=>le_rfl)
    (ae_of_all _ fun z=>A.valueLimit (z 0))
  have hR := weighted_square_tendsto μ ψ (fun n z=>deriv (A.f n) (z 0)) (fun z=>oddCutSlope D (z 0)) (fun _=>1)
    (fun n=>(((A.diff n).continuous_deriv (by norm_num)).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous).aestronglyMeasurable)
    (A.derivMeasurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
    aestronglyMeasurable_const A.nonneg zero_le_one
    (fun n=>ae_of_all _ fun z=>A.derivBound n (z 0)) A.derivBoundLim (ae_of_all _ fun z=>by norm_num) A.derivLimit
  simp only [integral_const_mul] at hL
  simp only [one_mul] at hR
  change E*(∫ z,(oddCut D (z 0)*ψ z)^2 ∂μ)≤∫ z,(oddCutSlope D (z 0)*ψ z)^2 ∂μ
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards with n
  let m:=axialMultiplier (0:Fin (k+3)) (A.f n) (A.diff n) A.C A.nonneg (A.bound n) (A.derivBound n)
  let v:=mulH1 K.region m u
  have hodd (x : ℝ) : A.f n (-x)= -A.f n x := smooth_odd_cut_odd D (robinMollRadius 1 n) x
  have hO:=thin_odd_smooth_weight_orthogonal k hD hε u heven (A.f n) (A.diff n) hodd A.C A.nonneg (A.bound n) (A.derivBound n)
  change ⟪H1Mass K.region u,H1Mass K.region v⟫_ℝ=0 at hO
  have hN' : ‖H1Mass K.region u‖=1:=hN
  have H:=robin_second_rayleigh_orthogonal K hb u v hu hN' hO
  have HI:=thin_axial_weight_identity k K u hu (A.f n) (A.diff n) A.C A.nonneg (A.bound n) (A.derivBound n)
  change robinActualQ K b v-robinEigenvalue K b 0*‖H1Mass K.region v‖^2=∫ z,(deriv (A.f n) (z 0)*ψ z)^2 ∂μ at HI
  have hmass : ‖H1Mass K.region v‖^2=∫ z,(A.f n (z 0)*ψ z)^2 ∂μ :=
    thin_axial_weight_mass_sq k K.region u (A.f n) (A.diff n) A.C A.nonneg (A.bound n) (A.derivBound n)
  change E*(∫ z,(A.f n (z 0)*ψ z)^2 ∂μ)≤∫ z,(deriv (A.f n) (z 0)*ψ z)^2 ∂μ
  rw [←hmass,←HI]
  dsimp [E]
  linarith
#print axioms thin_odd_gap_limit
end RobinFull
