import RobinActualH1Core
import SteklovWeakGlue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology NNReal
namespace RobinFull
set_option maxHeartbeats 2000000

theorem smooth_lip_region {n : ℕ} (D : Region n) {u : Point n → ℝ} (hu : ContDiff ℝ 1 u) :
    ∃ L : ℝ≥0, LipschitzOnWith L u (closure D.carrier) := by
  obtain ⟨M,hM⟩ := (D.compactClosure.image (hu.continuous_fderiv (by norm_num))).isBounded.exists_norm_le
  refine ⟨M.toNNReal,Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (hu.differentiable (by norm_num)).differentiableAt) ?_ D.convex.closure⟩
  intro x hx
  have H := hM _ (mem_image_of_mem (fderiv ℝ u) hx)
  exact_mod_cast H.trans (le_max_left M 0)

theorem smooth_weak_pair {n : ℕ} (D : Region n) {u φ : Point n → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ)
    (hD : tsupport φ ⊆ D.carrier) (i : Fin n) :
    (∫ z in D.carrier, bulkPartial i u z * φ z) =
      -(∫ z in D.carrier, u z * bulkPartial i φ z) := by
  obtain ⟨L,hL⟩ := smooth_lip_region D hu
  obtain ⟨A,hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hC hφ le_rfl
  have H := SharpSteklov.weak_lineDeriv_open_of_lipschitzOn volume D.open_carrier
    (hL.mono subset_closure) hA hC hD (EuclideanSpace.single i (1:ℝ))
  have hu' (z : Point n) := (hu.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
    (x:=z) (v:=EuclideanSpace.single i (1:ℝ))
  have hφ' (z : Point n) := (hφ.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
    (x:=z) (v:=EuclideanSpace.single i (1:ℝ))
  simp only [bulkPartial,←hu',←hφ']
  exact H

def bulkPair {n : ℕ} (D : Region n) (φ : Point n → ℝ) (hφ : Continuous φ)
    (v : BulkL2 D.carrier) : ℝ :=
  ⟪(cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet hφ).toLp φ,v⟫_ℝ

theorem bulk_pair_cont {n : ℕ} (D : Region n) (φ : Point n → ℝ) (hφ : Continuous φ) :
    Continuous (bulkPair D φ hφ) := continuous_const.inner continuous_id

theorem bulk_pair_integral {n : ℕ} (D : Region n) (φ : Point n → ℝ) (hφ : Continuous φ)
    (v : BulkL2 D.carrier) :
    bulkPair D φ hφ v = ∫ z, φ z * v z ∂BulkMeasure D.carrier := by
  rw [bulkPair,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet hφ).coeFn_toLp] with z hz
  simp [hz,mul_comm]

theorem bulk_pair_actual {n : ℕ} (D : Region n) (φ : Point n → ℝ) (hφ : Continuous φ)
    {f : Point n → ℝ} (hf : MemLp f 2 (BulkMeasure D.carrier)) :
    bulkPair D φ hφ (hf.toLp f) = ∫ z,φ z * f z ∂BulkMeasure D.carrier := by
  rw [bulk_pair_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz]

theorem graph_weak {n : ℕ} (D : Region n) (u : H1 D) (i : Fin n)
    (φ : Point n → ℝ) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ)
    (hD : tsupport φ ⊆ D.carrier) :
    bulkPair D φ hφ.continuous (partialMap D.carrier i u.val) =
      -bulkPair D (bulkPartial i φ) (partial_continuous hφ i) (massMap D.carrier u.val) := by
  let S : Set (BulkGraph D.carrier) := {v | bulkPair D φ hφ.continuous (partialMap D.carrier i v) =
      -bulkPair D (bulkPartial i φ) (partial_continuous hφ i) (massMap D.carrier v)}
  have hS : IsClosed S := isClosed_eq
    ((bulk_pair_cont D _ _).comp (partialMap D.carrier i).continuous)
    (((bulk_pair_cont D _ _).comp (massMap D.carrier).continuous).neg)
  apply closure_minimal (s := (smoothCore D : Set (BulkGraph D.carrier))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  change bulkPair D φ hφ.continuous (partialMap D.carrier i (regionJet D f hf)) =
    -bulkPair D (bulkPartial i φ) (partial_continuous hφ i) (massMap D.carrier (regionJet D f hf))
  rw [regionJet_partial,regionJet_mass,bulk_pair_actual,bulk_pair_actual]
  simpa only [mul_comm (φ _) (bulkPartial i f _),mul_comm (bulkPartial i φ _) (f _)] using
    smooth_weak_pair D hf hφ hC hD i

#print axioms smooth_weak_pair
#print axioms bulk_pair_actual
#print axioms graph_weak
end RobinFull
