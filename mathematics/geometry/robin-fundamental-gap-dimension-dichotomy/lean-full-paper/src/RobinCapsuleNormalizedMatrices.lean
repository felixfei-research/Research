import RobinCapsuleNormalizedForms
import RobinCapsuleSmoothTrials
import RobinCapsuleProjectedUncut
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule EndoConnected
set_option maxHeartbeats 2400000
def capNormalizedMassBil (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (u v:H1 (capsuleActualCentered d D ε hε hD).region):ℝ:=
  ⟪H1Mass _ u,H1Mass _ v⟫_ℝ/ε^(d+1)
def capBoundaryWeightedLp (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (f:Ambient d→ℝ) (hf:Continuous f):
    Lp ℝ 2 (surfaceMeasure (capsuleActualCentered d D ε hε hD)) :=
  (surface_cont_memLp _ hf).toLp f
def capNormFormBil (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (β:ℝ) (u v:H1 (capsuleActualCentered d D ε hε hD).region)
    (b c:Lp ℝ 2 (surfaceMeasure (capsuleActualCentered d D ε hε hD))):ℝ:=
  ((∑ i:Fin (d+2),⟪partialMap _ i u.val,partialMap _ i v.val⟫_ℝ)+β*⟪b,c⟫_ℝ)/ε^(d+1)
theorem cap_normal_continuous (d:ℕ) (D ε:ℝ):Continuous (capsuleNormal d D ε) := by
  unfold capsuleNormal capsuleClamp onAxis
  have hh:Continuous (capsuleAxial d):=(capCoordinate (0:Fin (d+2))).continuous
  have H:Continuous (fun x:ℝ=>EuclideanSpace.single (0:Fin (d+2)) x):=by
    rw [show (fun x:ℝ=>EuclideanSpace.single (0:Fin (d+2)) x)=(fun x:ℝ=>x•EuclideanSpace.single 0 1) by funext x;ext i;by_cases hi:i=0 <;> simp [EuclideanSpace.single_apply,PiLp.smul_apply,hi]]
    exact continuous_id.smul continuous_const
  exact continuous_const.smul (continuous_id.sub (H.comp (continuous_const.max (hh.min continuous_const))))
def capBoundarySmooth (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (f:Ambient d→ℝ) (hf:Continuous f):=
  capBoundaryWeightedLp d hε hD (fun z=>capsuleNormal d D ε z 0*f z) (((capCoordinate (0:Fin (d+2))).continuous.comp (cap_normal_continuous d D ε)).mul hf)
theorem cap_boundary_smooth_ae (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:Continuous f):
    (fun z=>capBoundarySmooth d hε hD f hf z)=ᵐ[surfaceMeasure (capsuleActualCentered d D ε hε hD)] (fun z=>capsuleNormal d D ε z 0*f z) :=
  (surface_cont_memLp _ (((capCoordinate (0:Fin (d+2))).continuous.comp (cap_normal_continuous d D ε)).mul hf)).coeFn_toLp
theorem cap_boundary_smooth_combo (d N:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Fin N→Ambient d→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) (x:Fin N→ℝ):
    capBoundarySmooth d hε hD (smoothCombination f x) (smooth_combination_smooth hf x).continuous=
      ∑ i,x i•capBoundarySmooth d hε hD (f i) (hf i).continuous := by
  apply Lp.ext
  let μ:=surfaceMeasure (capsuleActualCentered d D ε hε hD)
  let w:=fun i:Fin N=>x i•capBoundarySmooth d hε hD (f i) (hf i).continuous
  have H (A:Finset (Fin N)):(fun z=>(∑ i∈A,w i:Lp ℝ 2 μ) z)=ᵐ[μ] (fun z=>∑ i∈A,w i z) := by
    induction A using Finset.induction_on with
    | empty => simpa using Lp.coeFn_zero (μ:=μ) (E:=ℝ) (p:=2)
    | @insert i A hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (w i) (∑ j∈A,w j),ih] with z hz hz'
      rw [hz]
      change w i z+(∑ j∈A,w j) z=_
      rw [hz']
  have H:=H Finset.univ
  have HH:∀ᵐ z ∂surfaceMeasure (capsuleActualCentered d D ε hε hD),∀ i:Fin N,(x i•capBoundarySmooth d hε hD (f i) (hf i).continuous: Lp ℝ 2 _) z=x i*(capsuleNormal d D ε z 0*f i z):=by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (x i) (capBoundarySmooth d hε hD (f i) (hf i).continuous),cap_boundary_smooth_ae d hε hD (hf i).continuous] with z h1 h2
    rw [h1]
    change x i*capBoundarySmooth d hε hD (f i) (hf i).continuous z=_
    rw [h2]
  filter_upwards [H,HH,cap_boundary_smooth_ae d hε hD (smooth_combination_smooth hf x).continuous] with z h1 h2 h3
  change (capBoundarySmooth d hε hD (smoothCombination f x) (smooth_combination_smooth hf x).continuous) z=(∑ i,w i) z
  rw [h1,h3]
  unfold smoothCombination w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_apply,h2]
  apply Finset.sum_congr rfl
  intro i hi
  ring
#print axioms cap_normal_continuous
#print axioms cap_boundary_smooth_ae
#print axioms cap_boundary_smooth_combo
end RobinFull
