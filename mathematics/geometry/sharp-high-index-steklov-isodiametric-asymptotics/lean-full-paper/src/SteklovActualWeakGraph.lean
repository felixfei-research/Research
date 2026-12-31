import SteklovGraphEstimates
import SteklovEuclideanWeakEnergy
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000

theorem steklov_smooth_lip (K : DiameterAlignedBody) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    ∃ L : ℝ≥0,LipschitzOnWith L u K.carrier := by
  obtain ⟨M,hM⟩:=(K.compact.image (hu.continuous_fderiv (by norm_num))).isBounded.exists_norm_le
  refine ⟨M.toNNReal,Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _=> (hu.differentiable (by norm_num)).differentiableAt) ?_ K.convex⟩
  intro x hx
  have H := hM _ (mem_image_of_mem (fderiv ℝ u) hx)
  exact_mod_cast H.trans (le_max_left M 0)

theorem steklov_smooth_weak_pair (K : DiameterAlignedBody) {u φ : Plane→ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ)
    (hD : tsupport φ⊆interior K.carrier) (i : Fin 2) :
    (∫ z in interior K.carrier,steklovPartial i u z*φ z)=
      -(∫ z in interior K.carrier,u z*steklovPartial i φ z) := by
  obtain ⟨L,hL⟩:=steklov_smooth_lip K hu
  have H:=actual_euclidean_weakH1_of_compact_Lipschitz K.compact isOpen_interior interior_subset hL
  have H' := (H.2 i).2 φ hφ hC hD
  have hu' (z : Plane) := (hu.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
    (x:=z) (v:=EuclideanSpace.single i (1:ℝ))
  have hφ' (z : Plane) := (hφ.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
    (x:=z) (v:=EuclideanSpace.single i (1:ℝ))
  simp only [steklovPartial,←hu',←hφ']
  exact H'

def steklovBulkPair (K : DiameterAlignedBody) (φ : Plane→ℝ) (hφ : Continuous φ)
    (v : SteklovBulkL2 K) : ℝ := ⟪(steklov_bulk_cont_memLp K hφ).toLp φ,v⟫_ℝ

theorem steklov_bulk_pair_cont (K : DiameterAlignedBody) (φ : Plane→ℝ) (hφ : Continuous φ) :
    Continuous (steklovBulkPair K φ hφ) := continuous_const.inner continuous_id

theorem steklov_bulk_pair_integral (K : DiameterAlignedBody) (φ : Plane→ℝ) (hφ : Continuous φ)
    (v : SteklovBulkL2 K) :
    steklovBulkPair K φ hφ v=∫ z,φ z*v z ∂steklovInteriorVolume K := by
  rw [steklovBulkPair,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(steklov_bulk_cont_memLp K hφ).coeFn_toLp] with z hz
  simp [hz,mul_comm]

theorem steklov_bulk_pair_actual (K : DiameterAlignedBody) (φ : Plane→ℝ) (hφ : Continuous φ)
    {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    steklovBulkPair K φ hφ (hf.toLp f)=∫ z,φ z*f z ∂steklovInteriorVolume K := by
  rw [steklov_bulk_pair_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz]

def steklovDerivMap (K : DiameterAlignedBody) (i : Fin 2) : SteklovGraph K→L[ℝ] SteklovBulkL2 K :=
  if i=0 then steklovDxMap K else steklovDyMap K

theorem steklov_smooth_derivMap (K : DiameterAlignedBody) (i : Fin 2) (f : Plane→ℝ) (hf : ContDiff ℝ 1 f) :
    steklovDerivMap K i (steklovSmoothJet K f hf)=
      (steklov_bulk_cont_memLp K (steklov_partial_cont hf i)).toLp (steklovPartial i f) := by
  fin_cases i
  · rfl
  · rfl

theorem steklov_graph_weak (K : DiameterAlignedBody) (u : steklovH1 K) (i : Fin 2)
    (φ : Plane→ℝ) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ)
    (hD : tsupport φ⊆interior K.carrier) :
    steklovBulkPair K φ hφ.continuous (steklovDerivMap K i u.val)=
      -steklovBulkPair K (steklovPartial i φ) (steklov_partial_cont hφ i) (steklovMassMap K u.val) := by
  let S : Set (SteklovGraph K):={v | steklovBulkPair K φ hφ.continuous (steklovDerivMap K i v)=
      -steklovBulkPair K (steklovPartial i φ) (steklov_partial_cont hφ i) (steklovMassMap K v)}
  have hS : IsClosed S:=isClosed_eq
    ((steklov_bulk_pair_cont K _ _).comp (steklovDerivMap K i).continuous)
    (((steklov_bulk_pair_cont K _ _).comp (steklovMassMap K).continuous).neg)
  apply closure_minimal (s:=(steklovSmoothCore K:Set (SteklovGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  change steklovBulkPair K φ hφ.continuous (steklovDerivMap K i (steklovSmoothJet K f hf))=
   -steklovBulkPair K (steklovPartial i φ) (steklov_partial_cont hφ i) ((steklov_bulk_cont_memLp K hf.continuous).toLp f)
  rw [steklov_smooth_derivMap,steklov_bulk_pair_actual,steklov_bulk_pair_actual]
  simpa only [mul_comm (φ _) (steklovPartial i f _),mul_comm (steklovPartial i φ _) (f _)] using steklov_smooth_weak_pair K hf hφ hC hD i

#print axioms steklov_smooth_weak_pair
#print axioms steklov_bulk_pair_actual
#print axioms steklov_graph_weak
end SharpSteklov
