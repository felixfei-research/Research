import RobinAlignedPhysicalFiberLower
import RobinDivergentPotential
import RobinPhysicalEigenPair
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1300000
theorem aligned_ground_eq_mu (K : DiameterAlignedBody) (β : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    alignedFiberGround K β x=sliceUnitMu β (K.width x) := by
  unfold alignedFiberGround sliceGroundEnergy sliceUnitMu sliceHalfWidth DiameterAlignedBody.width
  simp [alignedFloorExt,alignedRoofExt,Set.piecewise,hx]
  congr 3 <;> ring
theorem aligned_fiber_gap_lower_uniform (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) : π^2/(alignedThickness K)^2≤alignedFiberGap K β x := by
  let w:=K.width x
  have hw:0<w:=sub_pos.mpr (aligned_width_positive K hx)
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  have hW:w≤alignedThickness K:=(aligned_thickness_spec K).2.2 x (Ioo_subset_Icc_self hx)
  have hG:=gap_strictMono.monotoneOn (show (0:ℝ)∈Ici 0 by simp) (show w/2*β∈Ici 0 from mul_nonneg (div_nonneg hw.le (by norm_num)) hβ) (mul_nonneg (div_nonneg hw.le (by norm_num)) hβ)
  rw [gap_zero] at hG
  have h1 : π^2/w^2≤alignedFiberGap K β x := by
    unfold alignedFiberGap sliceGapEnergy sliceGroundEnergy sliceHalfWidth
    simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
    change π^2/w^2≤(oddRoot ((w/2)*β)/(w/2))^2-(evenRoot ((w/2)*β)/(w/2))^2
    simp only [div_pow]
    rw [←sub_div]
    have H : π^2/w^2=(π/2)^2/(w/2)^2:=by field_simp [hw.ne']
    rw [H]
    rw [show w^2/2^2=(w/2)^2 by rw [div_pow]]
    exact div_le_div_of_nonneg_right hG (sq_nonneg (w/2))
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hw) (pow_le_pow_left₀ hw.le hW 2)).trans h1
def alignedClippedPotential (K : DiameterAlignedBody) (β C x : ℝ) :=
  min C (max 0 (alignedFiberGround K β x-alignedThreshold K β))
theorem aligned_clipped_potential_bound (K : DiameterAlignedBody) {β C : ℝ} (hβ : 0<β) (hC : 0≤C)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    alignedThreshold K β+alignedClippedPotential K β C x≤alignedFiberGround K β x := by
  unfold alignedClippedPotential
  have H:=aligned_potential_nonneg K hβ hx
  change 0≤sliceUnitMu β (K.width x)-alignedThreshold K β at H
  rw [aligned_ground_eq_mu K β hx,max_eq_right H]
  linarith [min_le_right C (sliceUnitMu β (K.width x)-alignedThreshold K β)]
theorem aligned_shifted_physical_lower (K : DiameterAlignedBody) {β E C : ℝ} (hβ : 0<β) (hC : 0≤C)
    (u : H1 (alignedRobinRegion K))
    (hu : WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm : ‖H1Mass (alignedRobinRegion K) u‖=1) :
    ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2+
      (∫ z,alignedClippedPotential K β C (euclideanX z)*(H1Mass (alignedRobinRegion K) u z)^2
         ∂BulkMeasure (alignedRobinRegion K).carrier)+
      (π^2/(alignedThickness K)^2)*‖alignedRemainderLp K β (H1Mass (alignedRobinRegion K) u)‖^2≤
       E-alignedThreshold K β := by
  let J:=alignedRobinRegion K
  let ν:=alignedThreshold K β
  let b:=π^2/(alignedThickness K)^2
  let q:=alignedClippedPotential K β C
  let a (x:ℝ):=ν+q x
  have hν:0<ν:=aligned_threshold_pos K hβ
  have hb:0≤b:=by dsimp [b];positivity
  have hq : Measurable q:=measurable_const.min (measurable_const.max ((aligned_fiber_ground_measurable K β).sub measurable_const))
  have hq0 (x:ℝ):0≤q x:=le_min hC (le_max_left _ _)
  have hqB (x:ℝ):q x≤C:=min_le_left _ _
  have hA:=aligned_physical_fiber_lower K hβ.le u (a:=a) (b:=fun _=>b)
    (measurable_const.add hq) measurable_const (C:=ν+C+b) (by linarith)
    (fun x=>add_nonneg hν.le (hq0 x)) (fun _=>hb) (fun x=>by dsimp [a];linarith [hqB x])
    (fun _=>by linarith) (fun x hx=>aligned_clipped_potential_bound K hβ hC hx)
    (fun x hx=>aligned_fiber_gap_lower_uniform K hβ.le hx)
  have hF : Integrable (fun z=>(H1Mass J u z)^2) (BulkMeasure J.carrier):=(Lp.memLp (H1Mass J u)).integrable_sq
  have hQ : Integrable (fun z=>q (euclideanX z)*(H1Mass J u z)^2) (BulkMeasure J.carrier):=
    hF.bdd_mul' (hq.comp euclideanX_lipschitz.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hq0 _)];exact hqB _)
  have heA : (∫ z,a (euclideanX z)*(H1Mass J u z)^2 ∂BulkMeasure J.carrier)=ν+
    ∫ z,q (euclideanX z)*(H1Mass J u z)^2 ∂BulkMeasure J.carrier := by
    simp only [a,add_mul]
    rw [integral_add (hF.const_mul _) hQ,integral_const_mul,←real_memLp_norm_sq_integral (Lp.memLp (H1Mass J u)),Lp.toLp_coeFn,hm,one_pow,mul_one]
  change (∫ z,a (euclideanX z)*(H1Mass J u z)^2 ∂BulkMeasure J.carrier)+
    (∫ z,b*(alignedRemainderLp K β (H1Mass J u) z)^2 ∂BulkMeasure J.carrier)≤_ at hA
  rw [heA,integral_const_mul,←real_memLp_norm_sq_integral (Lp.memLp (alignedRemainderLp K β (H1Mass J u))) ,Lp.toLp_coeFn] at hA
  have hE:=weak_robin_eigen_Q (alignedRobinCentered K) hu
  change robinActualQ (alignedRobinCentered K) β u=E*‖H1Mass J u‖^2 at hE
  rw [hm,one_pow,mul_one] at hE
  unfold robinActualQ at hE
  rw [Fin.sum_univ_two] at hE
  change ‖partialMap J.carrier 0 u.val‖^2+‖partialMap J.carrier 1 u.val‖^2+β*‖H1Trace (alignedRobinCentered K) u‖^2=E at hE
  change ‖partialMap J.carrier 0 u.val‖^2+_+b*‖alignedRemainderLp K β (H1Mass J u)‖^2≤E-ν
  linarith
#print axioms aligned_ground_eq_mu
#print axioms aligned_fiber_gap_lower_uniform
#print axioms aligned_clipped_potential_bound
#print axioms aligned_shifted_physical_lower
end RobinFull
