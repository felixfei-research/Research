import FrohlichActualClusterWave
/-! The actual symmetrized product of compact tests is itself a compact
physical test, for any translated second cluster. No artificial
coordinate cutoff or separate symmetry hypothesis is imposed. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

theorem actual_cluster_labeled_support_bound
    (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)
    (h:actualClusterLabeled F G z p s≠0):
    ‖p‖≤max 0 R+max 0 S+‖z‖:=by
  have hF:clusterLeftPoint p∈Function.support F.value:=by
    intro he
    apply h
    simp [actualClusterLabeled,he]
  have hG:clusterRightPoint z p∈Function.support G.value:=by
    intro he
    apply h
    simp [actualClusterLabeled,he]
  have hL:=hR _ hF
  have hR':=hS _ hG
  let C:=max 0 R+max 0 S+‖z‖
  have hC:0≤C:=by dsimp [C];positivity
  have hLC:R≤C:=by dsimp [C];linarith [le_max_right (0:ℝ) R,le_max_left (0:ℝ) S,norm_nonneg z]
  have hRC:S+‖z‖≤C:=by dsimp [C];linarith [le_max_right (0:ℝ) S,le_max_left (0:ℝ) R]
  have hXP:∀i:ι,‖p.1 (Sum.inl i)‖≤R:=fun i=>
    (norm_le_pi_norm (clusterLeftPoint p).1 i).trans ((le_max_left _ _).trans hL)
  have hYP:∀j:κ,‖p.1 (Sum.inr j)-z‖≤S:=fun j=>
    (norm_le_pi_norm (clusterRightPoint z p).1 j).trans ((le_max_left _ _).trans hR')
  have hAP:∀i:Fin a,‖p.2 (Fin.castAdd b i)‖≤R:=fun i=>
    (norm_le_pi_norm (clusterLeftPoint p).2 i).trans ((le_max_right _ _).trans hL)
  have hBP:∀j:Fin b,‖p.2 (Fin.natAdd a j)-z‖≤S:=fun j=>
    (norm_le_pi_norm (clusterRightPoint z p).2 j).trans ((le_max_right _ _).trans hR')
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    cases i with
    | inl i=>exact (hXP i).trans hLC
    | inr j=>
      calc
        ‖p.1 (Sum.inr j)‖=‖(p.1 (Sum.inr j)-z)+z‖:=by rw [sub_add_cancel]
        _≤‖p.1 (Sum.inr j)-z‖+‖z‖:=norm_add_le _ _
        _≤C:=(add_le_add_right (hYP j) _).trans hRC
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    apply Fin.addCases
    · intro i;exact (hAP i).trans hLC
    · intro j
      calc
        ‖p.2 (Fin.natAdd a j)‖=‖(p.2 (Fin.natAdd a j)-z)+z‖:=by rw [sub_add_cancel]
        _≤‖p.2 (Fin.natAdd a j)-z‖+‖z‖:=norm_add_le _ _
        _≤C:=(add_le_add_right (hBP j) _).trans hRC

theorem cluster_joint_perm_norm (p:PhysicalJointSpace (ι⊕κ) (a+b))
    (π:Equiv.Perm (ι⊕κ))(τ:Equiv.Perm (Fin (a+b))):
    ‖physicalJointPerm π τ p‖=‖p‖:=by
  apply le_antisymm
  · rw [Prod.norm_def]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact (norm_le_pi_norm p.1 (π i)).trans (le_max_left _ _)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact (norm_le_pi_norm p.2 (τ i)).trans (le_max_right _ _)
  · rw [Prod.norm_def]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      have H:‖(physicalJointPerm π τ p).1 (π.symm i)‖≤‖(physicalJointPerm π τ p).1‖:=norm_le_pi_norm _ _
      have H':(physicalJointPerm π τ p).1 (π.symm i)=p.1 i:=by simp [physicalJointPerm]
      rw [H'] at H
      exact H.trans (le_max_left _ _)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      have H:‖(physicalJointPerm π τ p).2 (τ.symm i)‖≤‖(physicalJointPerm π τ p).2‖:=norm_le_pi_norm _ _
      have H':(physicalJointPerm π τ p).2 (τ.symm i)=p.2 i:=by simp [physicalJointPerm]
      rw [H'] at H
      exact H.trans (le_max_right _ _)

theorem actual_cluster_wave_compact (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    HasCompactSupport (actualClusterWave F G z):=by
  obtain ⟨R,hR⟩:=F.compact.isCompact.isBounded.subset_closedBall (0:PhysicalJointSpace ι a)
  obtain ⟨S,hS⟩:=G.compact.isCompact.isBounded.subset_closedBall (0:PhysicalJointSpace κ b)
  let C:=max 0 R+max 0 S+‖z‖
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhysicalJointSpace (ι⊕κ) (a+b)) C)
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  apply hp
  ext s
  simp only [actual_cluster_wave_apply,PiLp.zero_apply]
  apply Finset.sum_eq_zero
  intro π _
  apply Finset.sum_eq_zero
  intro τ _
  have hz:actualClusterLabeled F G z (physicalJointPerm π τ p) (s∘π)=0:=by
    by_contra hn
    have H:=actual_cluster_labeled_support_bound F G z R S
      (fun p hp=>by simpa only [mem_closedBall,dist_zero_right] using hR (subset_tsupport _ hp))
      (fun p hp=>by simpa only [mem_closedBall,dist_zero_right] using hS (subset_tsupport _ hp)) _ _ hn
    rw [cluster_joint_perm_norm] at H
    exact not_le_of_gt h H
  rw [hz,mul_zero]

def actualClusterSectorTest (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    PhysicalSectorTest (ι⊕κ) q (a+b) where
  value:=actualClusterWave F G z
  smooth:=actual_cluster_wave_smooth F G z
  compact:=actual_cluster_wave_compact F G z
  fermionic:=actual_cluster_wave_fermionic F G z
  bosonic:=actual_cluster_wave_bosonic F G z

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_wave_compact
