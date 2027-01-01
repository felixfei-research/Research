import RobinAmbientLinearMap
import RobinVariableEnergyLower
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
def ambientRestrictLinear (D A : Region dim) (hDA : D.carrier⊆A.carrier) : BulkGraph A.carrier→ₗ[ℝ]BulkGraph D.carrier where
  toFun := ambientRestrictGraph D A hDA
  map_add' u v := by
    apply bulk_graph_ext D
    · simp only [ambient_restrict_graph_mass,map_add]
    · intro i
      simp only [ambient_restrict_graph_partial,map_add]
  map_smul' a u := by
    apply bulk_graph_ext D
    · simp only [ambient_restrict_graph_mass,map_smul,RingHom.id_apply]
    · intro i
      simp only [ambient_restrict_graph_partial,map_smul,RingHom.id_apply]

theorem joint_graph_weak_combination (A : Region dim) (D : ℕ→Region dim) {N : ℕ}
    (u : ∀ n,Fin N→H1 (D n)) (v : Fin N→BulkGraph A.carrier)
    (hw : ∀ i (L : BulkGraph A.carrier→L[ℝ]ℝ),
      Tendsto (fun n=>L (ambientGraph (D n) A (u n i))) atTop (𝓝 (L (v i)))) (a : Fin N→ℝ)
    (L : BulkGraph A.carrier→L[ℝ]ℝ) :
    Tendsto (fun n=>L (ambientGraph (D n) A (∑ i,a i•u n i))) atTop (𝓝 (L (∑ i,a i•v i))) := by
  have H : Tendsto (fun n=>∑ i,a i*L (ambientGraph (D n) A (u n i))) atTop (𝓝 (∑ i,a i*L (v i))) :=
    tendsto_finset_sum _ (fun i _=>tendsto_const_nhds.mul (hw i L))
  have he (n : ℕ) : L (ambientGraph (D n) A (∑ i,a i•u n i))=∑ i,a i*L (ambientGraph (D n) A (u n i)) := by
    change L (ambientGraphLinear (D n) A (∑ i,a i•u n i))=_
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  simp_rw [he]
  simpa only [map_sum,map_smul,smul_eq_mul] using H

theorem joint_graph_mass_combination (A : Region dim) (D : ℕ→Region dim) {N : ℕ}
    (u : ∀ n,Fin N→H1 (D n)) (v : Fin N→BulkGraph A.carrier)
    (hm : ∀ i,Tendsto (fun n=>massMap A.carrier (ambientGraph (D n) A (u n i))) atTop (𝓝 (massMap A.carrier (v i))))
    (a : Fin N→ℝ) :
    Tendsto (fun n=>massMap A.carrier (ambientGraph (D n) A (∑ i,a i•u n i))) atTop
      (𝓝 (massMap A.carrier (∑ i,a i•v i))) := by
  have H : Tendsto (fun n=>∑ i,a i•massMap A.carrier (ambientGraph (D n) A (u n i))) atTop
      (𝓝 (∑ i,a i•massMap A.carrier (v i))) :=
    tendsto_finset_sum _ (fun i _=>tendsto_const_nhds.smul (hm i))
  have he (n : ℕ) : massMap A.carrier (ambientGraph (D n) A (∑ i,a i•u n i))=
      ∑ i,a i•massMap A.carrier (ambientGraph (D n) A (u n i)) := by
    change massMap A.carrier (ambientGraphLinear (D n) A (∑ i,a i•u n i))=_
    simp only [map_sum,map_smul]
    rfl
  simp_rw [he]
  simpa only [map_sum,map_smul] using H

theorem joint_restrict_combination (A K : Region dim) (hKA : K.carrier⊆A.carrier)
    {N : ℕ} (v : Fin N→BulkGraph A.carrier)
    (hv : ∀ i,ambientRestrictGraph K A hKA (v i)∈H1 K) (a : Fin N→ℝ) :
    ambientRestrictGraph K A hKA (∑ i,a i•v i)=
      (∑ i,a i•(⟨ambientRestrictGraph K A hKA (v i),hv i⟩ : H1 K)).val := by
  change ambientRestrictLinear K A hKA (∑ i,a i•v i)=_
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul]
  rfl
#print axioms ambientRestrictLinear
#print axioms joint_graph_weak_combination
#print axioms joint_graph_mass_combination
#print axioms joint_restrict_combination
end RobinFull
