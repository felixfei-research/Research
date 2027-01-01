import RobinActualBulkGraph
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
set_option maxHeartbeats 2000000
structure Region (n : ℕ) where
  carrier : Set (Point n)
  open_carrier : IsOpen carrier
  bounded : Bornology.IsBounded carrier
  convex : Convex ℝ carrier
  nonempty : carrier.Nonempty

theorem Region.compactClosure {n : ℕ} (D : Region n) : IsCompact (closure D.carrier) :=
  D.bounded.isCompact_closure

instance {n : ℕ} (D : Region n) : IsFiniteMeasure (BulkMeasure D.carrier) := ⟨by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (measure_mono subset_closure).trans_lt D.compactClosure.measure_lt_top⟩

abbrev regionJet {n : ℕ} (D : Region n) (f : Point n → ℝ) (hf : ContDiff ℝ 1 f) :=
  smoothJet D.compactClosure subset_closure D.open_carrier.measurableSet f hf

theorem regionJet_mass {n : ℕ} (D : Region n) (f : Point n → ℝ) (hf : ContDiff ℝ 1 f) :
    massMap D.carrier (regionJet D f hf) =
      (cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet hf.continuous).toLp f :=
  rfl

theorem regionJet_partial {n : ℕ} (D : Region n) (f : Point n → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin n) :
    partialMap D.carrier i (regionJet D f hf) =
      (cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet (partial_continuous hf i)).toLp (bulkPartial i f) :=
  rfl

theorem bulkGraph_ext {n : ℕ} {Ω : Set (Point n)} {u v : BulkGraph Ω}
    (hm : massMap Ω u = massMap Ω v)
    (hg : ∀ i : Fin n, partialMap Ω i u = partialMap Ω i v) : u = v := by
  apply sub_eq_zero.mp
  have h := bulk_graph_norm_sq Ω (u-v)
  rw [map_sub,hm,sub_self] at h
  have H (i : Fin n) : partialMap Ω i (u-v) = 0 := by rw [map_sub,hg i,sub_self]
  simp only [H,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,add_zero] at h
  exact norm_eq_zero.mp (pow_eq_zero h)

theorem regionJet_zero {n : ℕ} (D : Region n) :
    regionJet D 0 contDiff_const = 0 := by
  apply bulkGraph_ext
  · simp [regionJet_mass]
  · intro i
    have h : bulkPartial i (0 : Point n → ℝ) = 0 := by
      funext z
      simp [bulkPartial]
    rw [regionJet_partial, map_zero]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [(cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet (partial_continuous (contDiff_const : ContDiff ℝ 1 (0 : Point n → ℝ)) i)).coeFn_toLp] with x hx
    exact hx.trans (congrFun h x)

theorem regionJet_add {n : ℕ} (D : Region n) (f g : Point n → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    regionJet D (f+g) (hf.add hg) = regionJet D f hf + regionJet D g hg := by
  apply bulkGraph_ext
  · rw [map_add,regionJet_mass,regionJet_mass,regionJet_mass,← MemLp.toLp_add]
  · intro i
    rw [map_add,regionJet_partial,regionJet_partial,regionJet_partial,← MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply ae_of_all
    intro x
    simp only [bulkPartial, fderiv_add (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt, ContinuousLinearMap.add_apply,Pi.add_apply]

theorem regionJet_smul {n : ℕ} (D : Region n) (a : ℝ) (f : Point n → ℝ)
    (hf : ContDiff ℝ 1 f) :
    regionJet D (a • f) (hf.const_smul a) = a • regionJet D f hf := by
  apply bulkGraph_ext
  · rw [map_smul,regionJet_mass,regionJet_mass,← MemLp.toLp_const_smul]
  · intro i
    rw [map_smul,regionJet_partial,regionJet_partial,← MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply ae_of_all
    intro x
    simp only [bulkPartial,fderiv_const_smul (hf.differentiable (by norm_num)).differentiableAt,
      ContinuousLinearMap.smul_apply,Pi.smul_apply]

def smoothCore {n : ℕ} (D : Region n) : Submodule ℝ (BulkGraph D.carrier) where
  carrier := {u | ∃ f : Point n → ℝ, ∃ hf : ContDiff ℝ 1 f, u = regionJet D f hf}
  zero_mem' := ⟨0,contDiff_const,(regionJet_zero D).symm⟩
  add_mem' := by
    rintro u v ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,(regionJet_add D f g hf hg).symm⟩
  smul_mem' := by
    rintro a u ⟨f,hf,rfl⟩
    exact ⟨a • f,hf.const_smul a,(regionJet_smul D a f hf).symm⟩

def H1 {n : ℕ} (D : Region n) : Submodule ℝ (BulkGraph D.carrier) := (smoothCore D).topologicalClosure

instance {n : ℕ} (D : Region n) : CompleteSpace (H1 D) :=
  (Submodule.isClosed_topologicalClosure (smoothCore D)).completeSpace_coe

#print axioms regionJet_add
#print axioms regionJet_smul
#print axioms H1
end RobinFull
