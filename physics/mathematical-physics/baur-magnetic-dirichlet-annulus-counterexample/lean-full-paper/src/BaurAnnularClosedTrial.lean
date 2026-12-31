import BaurAnnularDirichletMembership
import BaurActualAnnularPhysicalTrial
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000
variable {n:ℕ} {l u:ℝ}

theorem baur_generic_mode_graph_mem (B:ℝ) (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (i:Fin n):
    baurMagGraph B (actualGenericFamilyMode A i)∈baurMagH10 B (actualAnnulus l u) := by
  obtain ⟨K,hK⟩:=actual_generic_plane_zero_lipschitz (A.profile i) hl hlu i
  exact baur_annular_lipschitz_dirichlet B hl hK (actual_generic_plane_zero_compact (A.profile i) hlu i)
    (actual_generic_plane_zero_ae_differentiable (A.profile i) hl hlu i)
    (actual_generic_plane_zero_outside (A.profile i) hlu i)

theorem baur_ToLp_finset_sum {ι:Type*} (s:Finset ι) (f:ι→ℂ→ℂ)
    (hf:∀ i∈s,MemLp (f i) 2 volume):
    baurPlaneToLp (∑ i∈s,f i)=∑ i∈s,baurPlaneToLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [baurPlaneToLp,MemLp.zero]
  | @insert a s ha ih=>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hs:MemLp (∑ i∈s,f i) 2 volume:=by
      rw [show (∑ i∈s,f i)=(fun z=>∑ i∈s,f i z) by funext z; simp [Finset.sum_apply]]
      exact memLp_finset_sum s (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
    rw [baur_plane_ToLp_add (hf a (Finset.mem_insert_self _ _)) hs]
    rw [ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))]

theorem baur_ToLp_linear_combo {ι:Type*} [Fintype ι] (f:ι→ℂ→ℂ)
    (hf:∀ i,MemLp (f i) 2 volume) (c:ι→ℂ):
    baurPlaneToLp (fun z=>∑ i,c i*f i z)=∑ i,c i•baurPlaneToLp (f i) := by
  have hEq:(fun z=>∑ i,c i*f i z)=∑ i,c i•f i:=by funext z;simp [Finset.sum_apply,smul_eq_mul]
  rw [hEq,baur_ToLp_finset_sum _ _ (fun i _=>(hf i).const_smul (c i))]
  simp_rw [baur_plane_ToLp_smul (hf _)]

theorem baur_generic_combination_graph_sum (B:ℝ) (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    baurMagGraph B (actualGenericCombination A c)=∑ i,c i•baurMagGraph B (actualGenericFamilyMode A i) := by
  have hF(i:Fin n):MemLp (actualGenericFamilyMode A i) 2 volume:=by
    obtain ⟨K,hK⟩:=actual_generic_plane_zero_lipschitz (A.profile i) hl hlu i
    exact hK.continuous.memLp_of_hasCompactSupport (actual_generic_plane_zero_compact (A.profile i) hlu i)
  have hG(v:ℂ)(i:Fin n):MemLp (baurMagD B (actualGenericFamilyMode A i) v) 2 volume:=by
    obtain ⟨K,hK⟩:=actual_generic_plane_zero_lipschitz (A.profile i) hl hlu i
    exact baur_magD_lipschitz_memLp B hK (actual_generic_plane_zero_compact (A.profile i) hlu i) v
  have hD(v:ℂ):baurPlaneToLp (baurMagD B (actualGenericCombination A c) v)=
      ∑ i,c i•baurPlaneToLp (baurMagD B (actualGenericFamilyMode A i) v) := by
    rw [←baur_ToLp_linear_combo _ (hG v) c]
    have he:baurMagD B (actualGenericCombination A c) v =ᵐ[volume]
        (fun z=>∑ i,c i*baurMagD B (actualGenericFamilyMode A i) v z):=by
      filter_upwards [actual_generic_family_differentiable_ae A hl hlu] with z hz
      exact actual_generic_combination_magnetic_linear B A c z v hz
    have hm:MemLp (fun z=>∑ i,c i*baurMagD B (actualGenericFamilyMode A i) v z) 2 volume:=
      memLp_finset_sum _ (fun i _=>(hG v i).const_mul (c i))
    apply Lp.ext
    exact (baur_plane_ToLp_ae ((memLp_congr_ae he).mpr hm)).trans (he.trans (baur_plane_ToLp_ae hm).symm)
  apply Prod.ext
  · simp only [baurMagGraph,Prod.fst_sum,Prod.smul_fst]
    exact baur_ToLp_linear_combo _ hF c
  · apply Prod.ext
    · simp only [baurMagGraph,Prod.snd_sum,Prod.smul_snd,Prod.fst_sum,Prod.smul_fst]
      exact hD 1
    · simp only [baurMagGraph,Prod.snd_sum,Prod.smul_snd]
      exact hD Complex.I

theorem baur_generic_combination_graph_integrals (B:ℝ) (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    baurMagMass (baurMagGraph B (actualGenericCombination A c))=
      ∫ z,‖actualGenericCombination A c z‖^2 ∂actualGenericAnnularMeasure l u ∧
    baurMagEnergy (baurMagGraph B (actualGenericCombination A c))=
      ∫ z,actualMagneticEnergyDensity B (actualGenericCombination A c) z ∂actualGenericAnnularMeasure l u := by
  obtain ⟨K,hK⟩:=actual_generic_combination_lipschitz A hl hlu c
  have hc:=actual_generic_combination_compact A hlu c
  have h0:∀ z,z∉actualAnnulus l u→actualGenericCombination A c z=0:=(actual_generic_combination_weak_H1 A hl hlu c).1
  have hL(z:ℂ)(hz:‖z‖≤l):actualGenericCombination A c z=0:=h0 z (fun h=>not_lt_of_ge hz h.1)
  have hR(z:ℂ)(hz:u≤‖z‖):actualGenericCombination A c z=0:=h0 z (fun h=>not_lt_of_ge hz h.2)
  constructor
  · unfold baurMagMass baurMagGraph
    rw [baur_plane_ToLp_square (hK.continuous.memLp_of_hasCompactSupport hc),baur_disk_punctured_state_global hL hR]
    rfl
  · unfold baurMagEnergy baurMagGraph
    simp only
    rw [baur_plane_ToLp_square (baur_magD_lipschitz_memLp B hK hc 1),
      baur_plane_ToLp_square (baur_magD_lipschitz_memLp B hK hc Complex.I),
      ←integral_add ((baur_magD_lipschitz_memLp B hK hc 1).integrable_norm_pow (p:=2) (by norm_num))
      ((baur_magD_lipschitz_memLp B hK hc Complex.I).integrable_norm_pow (p:=2) (by norm_num))]
    exact baur_disk_punctured_energy_global B hL hR

theorem baur_generic_closed_trial (B:ℝ) (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (γ:ℝ)
    (hM:∀ i,0<actualGenericFamilyMass A i) (hE:∀ i,actualGenericFamilyEnergy B A i<γ*actualGenericFamilyMass A i):
    ∃ Z:Fin n→BaurPlaneAmbient,(∀ i,Z i∈baurMagH10 B (actualAnnulus l u)) ∧
      ∀ c:Fin n→ℂ,c≠0→0<baurMagMass (∑ i,c i•Z i) ∧
        baurMagEnergy (∑ i,c i•Z i)<γ*baurMagMass (∑ i,c i•Z i) := by
  refine ⟨fun i=>baurMagGraph B (actualGenericFamilyMode A i),baur_generic_mode_graph_mem B A hl hlu,?_⟩
  intro c hc
  rw [←baur_generic_combination_graph_sum B A hl hlu c]
  rw [(baur_generic_combination_graph_integrals B A hl hlu c).1,(baur_generic_combination_graph_integrals B A hl hlu c).2]
  exact ⟨actual_generic_combination_mass_pos A hl hlu hM c hc,actual_generic_combination_rayleigh_strict B A hl hlu γ hE c hc⟩

#print axioms baur_generic_mode_graph_mem
#print axioms baur_generic_combination_graph_sum
#print axioms baur_generic_combination_graph_integrals
#print axioms baur_generic_closed_trial
end BaurAnnulus
