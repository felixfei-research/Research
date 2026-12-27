import ScottActualScaledMolecular

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
set_option maxHeartbeats 1500000

def spectatorIndices (e:Fin (d+3)≃Fin d⊕Fin 3):Finset (Fin (d+3)):=
  Finset.univ \ selectedTagIndices e

theorem spectator_indices_exact (e:Fin (d+3)≃Fin d⊕Fin 3):
    spectatorIndices e=Finset.univ.image (fun i:Fin d=>e.symm (.inl i)):=by
  classical
  ext i
  simp only [spectatorIndices,selectedTagIndices,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro h
    rcases hI:e i with j|j
    · exact ⟨j,e.symm_apply_eq.mpr hI.symm⟩
    · exact (h ⟨j,e.symm_apply_eq.mpr hI.symm⟩).elim
  · rintro ⟨j,hj⟩ ⟨k,hk⟩
    have h:e.symm (.inl j)=e.symm (.inr k):=hj.trans hk.symm
    exact Sum.noConfusion (e.symm.injective h)

theorem component_weight_partition (e:Fin (d+3)≃Fin d⊕Fin 3)(k:Space (d+3)):
    componentWeight (selectedTagIndices e) k+componentWeight (spectatorIndices e) k=kineticWeight k:=by
  rw [←component_weight_full]
  unfold componentWeight spectatorIndices
  rw [←mul_add]
  congr 1
  exact (add_comm _ _).trans (Finset.sum_sdiff (Finset.subset_univ _))

/-- The true full negative Laplacian is exactly the sum of the tag
and spectator component graphs on the full physical H² domain. -/
theorem actual_tagged_kinetic_partition (e:Fin (d+3)≃Fin d⊕Fin 3)(u:(A).domain):
    componentOnFull (selectedTagIndices e) u+componentOnFull (spectatorIndices e) u=A u:=by
  let U:=actualFourierUnitary (H:=H) (d:=d+3)
  apply U.injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (U (componentOnFull (selectedTagIndices e) u))
    (U (componentOnFull (spectatorIndices e) u)),component_on_full_fourier (selectedTagIndices e) u,
    component_on_full_fourier (spectatorIndices e) u,actual_free_kinetic_fourier_graph u] with k h0 h1 h2 h3
  rw [h0,Pi.add_apply,h1,h2,h3,←add_smul,component_weight_partition]

end
end ScottKinetic
#print axioms ScottKinetic.spectator_indices_exact
#print axioms ScottKinetic.actual_tagged_kinetic_partition
