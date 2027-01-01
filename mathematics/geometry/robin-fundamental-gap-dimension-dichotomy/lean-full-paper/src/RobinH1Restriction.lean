import RobinJointGraphLinear
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 1300000
variable {dim:ℕ}
theorem ambient_restrict_graph_norm (D A:Region dim) (hDA:D.carrier⊆A.carrier) (v:BulkGraph A.carrier) :
    ‖ambientRestrictGraph D A hDA v‖≤‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [bulk_graph_norm_sq,bulk_graph_norm_sq,ambient_restrict_graph_mass]
  have h0:=pow_le_pow_left₀ (norm_nonneg _) (endo_Lp_restrict_norm (Measure.restrict_mono hDA le_rfl) (massMap A.carrier v)) 2
  apply add_le_add h0
  apply Finset.sum_le_sum
  intro i _
  rw [ambient_restrict_graph_partial]
  exact pow_le_pow_left₀ (norm_nonneg _) (endo_Lp_restrict_norm (Measure.restrict_mono hDA le_rfl) (partialMap A.carrier i v)) 2
def ambientRestrictCLM (D A:Region dim) (hDA:D.carrier⊆A.carrier) : BulkGraph A.carrier→L[ℝ]BulkGraph D.carrier :=
  (ambientRestrictLinear D A hDA).mkContinuous 1 (fun v=>by simpa only [one_mul] using ambient_restrict_graph_norm D A hDA v)
theorem ambient_restrict_regionJet (D A:Region dim) (hDA:D.carrier⊆A.carrier) (f:Point dim→ℝ) (hf:ContDiff ℝ 1 f) :
    ambientRestrictGraph D A hDA (regionJet A f hf)=regionJet D f hf := by
  apply bulk_graph_ext
  · rw [ambient_restrict_graph_mass,regionJet_mass,regionJet_mass]
    apply Lp.ext
    rw [endo_Lp_restrict_actual]
  · intro i
    rw [ambient_restrict_graph_partial,regionJet_partial,regionJet_partial]
    apply Lp.ext
    rw [endo_Lp_restrict_actual]
theorem ambient_restrict_H1_mem (D A:Region dim) (hDA:D.carrier⊆A.carrier) (u:H1 A) :
    ambientRestrictGraph D A hDA u.val∈H1 D := by
  let T:=ambientRestrictCLM D A hDA
  have hSub : MapsTo T (smoothCore A:Set (BulkGraph A.carrier)) (closure (smoothCore D:Set (BulkGraph D.carrier))) := by
    rintro v ⟨f,hf,rfl⟩
    change ambientRestrictGraph D A hDA (regionJet A f hf)∈_
    rw [ambient_restrict_regionJet D A hDA f hf]
    exact subset_closure ⟨f,hf,rfl⟩
  exact closed_transfer (smoothCore A:Set (BulkGraph A.carrier)) (smoothCore D:Set (BulkGraph D.carrier)) T T.continuous hSub u.property
def restrictH1 (D A:Region dim) (hDA:D.carrier⊆A.carrier) (u:H1 A):H1 D:=
  ⟨ambientRestrictGraph D A hDA u.val,ambient_restrict_H1_mem D A hDA u⟩
theorem restrict_H1_norm (D A:Region dim) (hDA:D.carrier⊆A.carrier) (u:H1 A) : ‖restrictH1 D A hDA u‖≤‖u‖ :=
  ambient_restrict_graph_norm D A hDA u.val
theorem restrict_H1_mass_ae (D A:Region dim) (hDA:D.carrier⊆A.carrier) (u:H1 A) :
    (H1Mass D (restrictH1 D A hDA u):Point dim→ℝ)=ᵐ[BulkMeasure D.carrier] (H1Mass A u:Point dim→ℝ) := by
  change (endoLpRestrict (Measure.restrict_mono hDA le_rfl) (H1Mass A u):Point dim→ℝ)=ᵐ[_] _
  let f := H1Mass A u
  change (endoLpRestrict (Measure.restrict_mono hDA le_rfl) f : Point dim→ℝ)=ᵐ[_] f
  have he : (Lp.memLp f).toLp (f : Point dim→ℝ) = f := Lp.toLp_coeFn f _
  conv_lhs => rw [← he]
  rw [endo_Lp_restrict_actual]
  exact MemLp.coeFn_toLp _
#print axioms ambient_restrict_graph_norm
#print axioms ambient_restrict_regionJet
#print axioms ambient_restrict_H1_mem
#print axioms restrict_H1_norm
#print axioms restrict_H1_mass_ae
end RobinFull
