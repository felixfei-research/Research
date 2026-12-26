import NativeFockR146
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

def truncatedShiftedForm {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ):ℝ:=
  shiftedTestForm K (truncatePhysicalSectorTest K F) α

def physicalFormBoundConstant (ι:Type*)[Fintype ι](α:ℝ):ℝ:=
  2*actualInteractionMassBound α (1/2) (Fintype.card ι)+2

theorem physical_form_bound_constant_pos (ι:Type*)[Fintype ι](α:ℝ)(hα:0≤α):0<physicalFormBoundConstant ι α := by
  unfold physicalFormBoundConstant
  linarith only [actual_interaction_mass_bound_nonneg α (1/2) hα (by norm_num) (Fintype.card ι)]

theorem truncated_shifted_form_bounds {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    (1/2:ℝ)*physicalFockFormNormSq (physicalFockTruncatedGraph K F)≤truncatedShiftedForm K F α ∧
    truncatedShiftedForm K F α≤physicalFormBoundConstant ι α*physicalFockFormNormSq (physicalFockTruncatedGraph K F) := by
  rw [physical_fock_trunc_norm_sum]
  exact shifted_test_form_bounds K _ α hα

theorem truncated_shifted_form_cutoff {q K L:ℕ}(hKL:K≤L)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ):
    shiftedTestForm L (truncatePhysicalSectorTest K F) α=truncatedShiftedForm K F α := by
  unfold shiftedTestForm truncatedShiftedForm
  exact shiftedCore_cutoff hKL _ (fun n hn=>by
    unfold sectorTestValues truncatePhysicalSectorTest
    rw [if_neg (by omega)]
    rfl) α

theorem test_combine_trunc_diff_norm {q:ℕ}(K L:ℕ)(F G:∀ n,PhysicalSectorTest ι q n):
    freePhysicalFormNormSq (max K L) (sectorTestValues (testCombine (truncatePhysicalSectorTest K F) (truncatePhysicalSectorTest L G) (-1)))=
      physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph K F n-physicalFockTruncatedGraph L G n) := by
  let H:=testCombine (truncatePhysicalSectorTest K F) (truncatePhysicalSectorTest L G) (-1)
  have hD:(fun n=>physicalFockTruncatedGraph K F n-physicalFockTruncatedGraph L G n)=physicalFockTruncatedGraph (max K L) H:=
    funext (physical_fock_trunc_difference_graph K L F G)
  rw [hD,physical_fock_trunc_norm_sum]
  have hz:sectorTestValues H=sectorTestValues (truncatePhysicalSectorTest (max K L) H):=by
    funext n p
    unfold sectorTestValues
    by_cases hn:n<max K L
    · rw [truncatePhysicalSectorTest,if_pos hn]
    · rw [truncatePhysicalSectorTest,if_neg hn]
      unfold H testCombine truncatePhysicalSectorTest
      rw [if_neg (by omega:¬n<K),if_neg (by omega:¬n<L)]
      simp [combinePhysicalSectorTest,zeroPhysicalSectorTest]
  rw [hz]

theorem physical_full_graph_trunc_continuity {q:ℕ}(K L:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    |truncatedShiftedForm K F α-truncatedShiftedForm L G α|≤
      √(physicalFormBoundConstant ι α*physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph K F n-physicalFockTruncatedGraph L G n))*
      √(2*physicalFormBoundConstant ι α*(physicalFockFormNormSq (physicalFockTruncatedGraph K F)+physicalFockFormNormSq (physicalFockTruncatedGraph L G))) := by
  let M:=max K L
  let U:=truncatePhysicalSectorTest K F
  let V:=truncatePhysicalSectorTest L G
  have hu:shiftedTestForm M U α=truncatedShiftedForm K F α:=truncated_shifted_form_cutoff (le_max_left _ _) F α
  have hv:shiftedTestForm M V α=truncatedShiftedForm L G α:=truncated_shifted_form_cutoff (le_max_right _ _) G α
  rw [←hu,←hv]
  apply (shifted_test_form_difference M U V α hα).trans
  apply mul_le_mul
  · apply Real.sqrt_le_sqrt
    have h:=(shifted_test_form_bounds M (testCombine U V (-1)) α hα).2
    change _≤physicalFormBoundConstant ι α*freePhysicalFormNormSq M (sectorTestValues (testCombine U V (-1))) at h
    rw [test_combine_trunc_diff_norm K L F G] at h
    exact h
  · apply Real.sqrt_le_sqrt
    apply (shifted_test_form_plus_le M U V α hα).trans
    rw [hu,hv]
    have hF:=(truncated_shifted_form_bounds K F α hα).2
    have hG:=(truncated_shifted_form_bounds L G α hα).2
    linarith only [hF,hG]
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

end NeutralFrohlichFock
