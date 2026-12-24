import LiebActualRealHarrimanConfigApprox

/-! The finite-headed version of the original scalar pure filler
M=(sum |D_z|²)^(1/2), multiplied by the genuine particle chamber sign.
Actual finite-vector norm chain rule and wall quotient integrals
derive the physical weak Sobolev graph and exact gradient isometry.
No separate zero-trace axiom for the wall is imposed. -/
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d M : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_finite_config_vector_measurable (v : Fin M→X→ℝ)
    (hv : ∀ k,Measurable (v k)) : Measurable (actualFiniteConfigVector v) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M=>ℝ)).measurable.comp (measurable_pi_lambda _ hv)

theorem actual_finite_config_root_ratio (F : Fin M→ActualPhysicalConfigApprox N d ℝ)
    (L : X→ℝ)
    (hRatio : ∀ k,Integrable (fun x=>((F k).value x/L x)^2)) :
    let P := actualFiniteConfigApprox F
    Integrable (fun x=>(P.root x/L x)^2) ∧
    (∫ x,(P.root x/L x)^2)=∑ k,∫ x,((F k).value x/L x)^2 := by
  let P := actualFiniteConfigApprox F
  have hEq (x : X) : (P.root x/L x)^2=∑ k,((F k).value x/L x)^2 := by
    change (‖actualFiniteConfigVector (fun k=>(F k).value) x‖/L x)^2=_
    rw [div_pow,actual_finite_config_vector_sq,Finset.sum_div]
    simp_rw [div_pow]
  change Integrable (fun x=>(P.root x/L x)^2) ∧ (∫ x,(P.root x/L x)^2)=_
  simp_rw [hEq]
  exact ⟨integrable_finset_sum _ (fun k _=>hRatio k),integral_finset_sum _ (fun k _=>hRatio k)⟩

theorem actual_finite_config_norm_energy (F : Fin M→ActualPhysicalConfigApprox N d ℝ)
    (i : I) (x : X) :
    let P := actualFiniteConfigApprox F
    (P.root x)^2=∑ k,((F k).value x)^2 ∧
    (∫ x,(P.rootJet i x)^2)≤∑ k,∫ x,((F k).jet i x)^2 := by
  let P := actualFiniteConfigApprox F
  refine ⟨actual_finite_config_vector_sq _ _,?_⟩
  have hI (k) := (memLp_two_iff_integrable_sq ((F k).jetMem i).aestronglyMeasurable).mp ((F k).jetMem i)
  have hI' : Integrable (fun x=>(P.rootJet i x)^2) :=
    (memLp_two_iff_integrable_sq ((actual_configuration_norm_memLp P).2 i).aestronglyMeasurable).mp ((actual_configuration_norm_memLp P).2 i)
  rw [←integral_finset_sum _ (fun k _=>hI k)]
  apply integral_mono hI' (integrable_finset_sum _ (fun k _=>hI k))
  intro x
  have hB : |P.rootJet i x|≤‖P.jet i x‖ := by
    change |inner ℝ (actualHilbertDirection (P.value x)) (P.jet i x)|≤_
    calc
      _ ≤ ‖actualHilbertDirection (P.value x)‖*‖P.jet i x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1*‖P.jet i x‖ := mul_le_mul_of_nonneg_right (actual_Hilbert_direction_bound (P.value x)) (norm_nonneg _)
      _ = _ := one_mul _
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hB
  rw [sq_abs] at hs
  exact hs.trans_eq (actual_finite_config_vector_sq _ _)

theorem actual_finite_config_signed_filler_weak
    (F : Fin M→ActualPhysicalConfigApprox N d ℝ)
    (hM : ∀ k,Measurable (F k).value) (hDM : ∀ k i,Measurable ((F k).jet i))
    (hRatio : ∀ (k : Fin M) (i j : Fin (N+1)),i<j→Integrable (fun x=>((F k).value x/actualParticleWall i j x)^2))
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let P := actualFiniteConfigApprox F
    let V (x : X) := actualParticleChamberSign N d x*P.root x
    let W (i : I) (x : X) := actualParticleChamberSign N d x*P.rootJet i x
    MemLp V 2 ∧ (∀ i,MemLp (W i) 2) ∧
    ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
      (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) V W ∧
    (∫ x,(V x)^2)=∑ k,∫ x,((F k).value x)^2 ∧
    (∀ i,(∫ x,(W i x)^2)≤∑ k,∫ x,((F k).jet i x)^2) := by
  let P := actualFiniteConfigApprox F
  have hPM : Measurable P.value := actual_finite_config_vector_measurable _ hM
  have hPDM (i) : Measurable (P.jet i) := actual_finite_config_vector_measurable _ (fun k=>hDM k i)
  have hV : Measurable P.root := hPM.norm
  have hD : Measurable (fun x=>actualHilbertDirection (P.value x)) := by
    unfold actualHilbertDirection
    exact (hPM.norm.inv).smul hPM
  have hW (i) : Measurable (P.rootJet i) := (continuous_inner (𝕜:=ℝ)).measurable.comp (hD.prodMk (hPDM i))
  obtain ⟨hRoot,hRJet⟩ := actual_configuration_norm_memLp P
  have hRI := (memLp_two_iff_integrable_sq hRoot.aestronglyMeasurable).mp hRoot
  have hRJI (i) := (memLp_two_iff_integrable_sq (hRJet i).aestronglyMeasurable).mp (hRJet i)
  have hR (i j : Fin (N+1)) (hij : i<j) :=
    (actual_finite_config_root_ratio F (actualParticleWall i j) (fun k=>hRatio k i j hij)).1
  have h := actual_physical_chamber_sign_gluing P.root P.rootJet hV hW hRI hRJI hR
    (actual_configuration_Hilbert_norm_weak_graph P) ε hε hεL
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans ?_,fun i=>(h.2.2.2.2 i).trans_le ?_⟩
  · have he (x : X) : (P.root x)^2=∑ k,((F k).value x)^2 := actual_finite_config_vector_sq _ _
    simp_rw [he]
    exact integral_finset_sum _ (fun k _=>(memLp_two_iff_integrable_sq (F k).valueMem.aestronglyMeasurable).mp (F k).valueMem)
  · exact (actual_finite_config_norm_energy F i (0:X)).2

#print axioms actual_finite_config_vector_measurable
#print axioms actual_finite_config_root_ratio
#print axioms actual_finite_config_norm_energy
#print axioms actual_finite_config_signed_filler_weak
end LiebFiniteSpinSewing
