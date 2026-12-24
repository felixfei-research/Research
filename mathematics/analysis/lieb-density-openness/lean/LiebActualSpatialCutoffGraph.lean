import LiebActualSpatialCompactCutoff

/-! Actual spatial compact multiplication preserves the supported
physical Dirichlet graph and removes strongly as its radius diverges,
with an O(1/R) derivative cost. This yields compact-bounded physical
approximants without changing the original domain. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_spatial_cutoff_value_limit (R : ℕ→ℝ) (hR : Tendsto R atTop atTop) (x:X) :
    Tendsto (fun n=>actualSpatialCutoff (R n) x) atTop (𝓝 1) := by
  have hI := tendsto_inv_atTop_zero.comp hR
  have h n := actual_spatial_cutoff_scaled (R n) x
  have hO : actualSpatialCutoff (N:=N) (d:=d) 1 (0:X)=1 := by
    simp only [actualSpatialCutoff,Pi.zero_apply,mul_zero]
    exact Finset.prod_eq_one fun i _=>actual_lattice_bump_properties.2.1 0 (by norm_num)
  rw [←hO]
  have ht := ((actual_spatial_cutoff_smooth (N:=N) (d:=d) 1).continuous.tendsto (0:X)).comp
    (by simpa only [zero_smul] using hI.smul (tendsto_const_nhds (x:=x)))
  exact ht.congr' (Eventually.of_forall fun n=>(h n).symm)

theorem actual_spatial_cutoff_graph (Ω : Set X) (F : ActualPhysicalConfigApprox N d H)
    (hF : ActualConfigDirichletSupported Ω F) (R : ℝ) (hR : 0<R) :
    ∃ G : ActualPhysicalConfigApprox N d H,ActualConfigDirichletSupported Ω G ∧
      G.value=(fun x=>actualSpatialCutoff R x • F.value x) ∧
      G.jet=(fun i x=>actualSpatialCutoff R x • F.jet i x+actualSpatialCutoffJet R i x • F.value x) ∧
      ∀ x∉actualSpatialBox R,G.value x=0 := by
  obtain ⟨C,hC,hbound⟩ := actual_spatial_cutoff_jet_bound (N:=N) (d:=d)
  let G := F.smulFunction (actualSpatialCutoff R) (actualSpatialCutoffJet R)
    (actual_spatial_cutoff_smooth R).continuous (actual_spatial_cutoff_jet_continuous R)
    (actual_spatial_cutoff_jet R) 1 (C/R) zero_le_one (div_nonneg hC hR.le)
    (fun x=>by rw [Real.norm_of_nonneg (actual_spatial_cutoff_bounds R x).1]; exact (actual_spatial_cutoff_bounds R x).2)
    (hbound R hR)
  refine ⟨G,?_,rfl,rfl,?_⟩
  · intro n
    obtain ⟨S,hS,hSO,hz⟩ := hF n
    refine ⟨S,hS,hSO,?_⟩
    intro x hx
    exact ⟨by simp [G,ActualPhysicalConfigApprox.smulFunction,(hz x hx).1],
      fun i=>by simp [G,ActualPhysicalConfigApprox.smulFunction,(hz x hx).1,(hz x hx).2 i]⟩
  · intro x hx
    change actualSpatialCutoff R x • F.value x=0
    rw [actual_spatial_cutoff_zero R hR x hx,zero_smul]

theorem actual_spatial_cutoff_strong_removal (F : ActualPhysicalConfigApprox N d H)
    (R : ℕ→ℝ) (hR : ∀ n,0<R n) (hRL : Tendsto R atTop atTop) :
    Tendsto (fun n=>∫ x,‖actualSpatialCutoff (R n) x • F.value x-F.value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualSpatialCutoff (R n) x • F.jet i x+
      actualSpatialCutoffJet (R n) i x • F.value x-F.jet i x‖^2) atTop (𝓝 0) := by
  have hS (f:X→H) (hf : MemLp f 2) :
      Tendsto (fun n=>∫ x,‖actualSpatialCutoff (R n) x • f x-f x‖^2) atTop (𝓝 0) := by
    have h := actual_variable_bounded_product_L2_limit volume (fun n=>actualSpatialCutoff (R n)) (fun _=>1)
      (fun _=>⟨zero_le_one,le_rfl⟩) aestronglyMeasurable_const f (fun _=>f)
      (fun n x=>actual_spatial_cutoff_bounds (R n) x)
      (fun n=>(actual_spatial_cutoff_smooth (R n)).continuous.aestronglyMeasurable)
      hf.aestronglyMeasurable (fun _=>hf.aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (fun _=>(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (fun _=>by simp) (by simp)
      (Eventually.of_forall fun x=>Or.inr (actual_spatial_cutoff_value_limit R hRL x))
    simpa only [one_smul] using h
  refine ⟨hS F.value F.valueMem,?_⟩
  intro i
  obtain ⟨C,hC,hb⟩ := actual_spatial_cutoff_jet_bound (N:=N) (d:=d)
  let P n x := actualSpatialCutoff (R n) x • F.jet i x
  let Q n x := actualSpatialCutoffJet (R n) i x • F.value x
  have hP n : MemLp (P n) 2 := actual_Hilbert_multiplier_memLp _ _ (actual_spatial_cutoff_smooth (R n)).continuous.aestronglyMeasurable (F.jetMem i) 1
    (fun x=>by rw [Real.norm_of_nonneg (actual_spatial_cutoff_bounds (R n) x).1]; exact (actual_spatial_cutoff_bounds (R n) x).2)
  have hQ n : MemLp (Q n) 2 := actual_Hilbert_multiplier_memLp _ _ (actual_spatial_cutoff_jet_continuous (R n) i).aestronglyMeasurable F.valueMem _ (hb _ (hR n) i)
  have hUp n : (∫ x,‖Q n x‖^2)≤(C/R n)^2*(∫ x,‖F.value x‖^2) := by
    rw [←integral_const_mul]
    apply integral_mono ((memLp_two_iff_integrable_sq_norm (hQ n).aestronglyMeasurable).mp (hQ n))
      (((memLp_two_iff_integrable_sq_norm F.valueMem.aestronglyMeasurable).mp F.valueMem).const_mul _)
    intro x
    change ‖Q n x‖^2≤_
    rw [show Q n x=actualSpatialCutoffJet (R n) i x • F.value x from rfl,norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (div_nonneg hC (hR n).le)).mpr (hb _ (hR n) i x)) (sq_nonneg _)
  have hQS : Tendsto (fun n=>∫ x,‖Q n x-(fun _=>0) x‖^2) atTop (𝓝 0) := by
    simp only [sub_zero]
    apply squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hUp
    have ht := (tendsto_const_nhds (x:=C)).mul (tendsto_inv_atTop_zero.comp hRL)
    simpa only [mul_zero,zero_pow (by norm_num : 2≠0),zero_mul,div_eq_mul_inv] using ht.pow 2 |>.mul (tendsto_const_nhds (x:=∫ x,‖F.value x‖^2))
  have h := actual_memLp_add_strong P Q (F.jet i) (fun _=>0) hP hQ (F.jetMem i) (by simp)
    (hS _ (F.jetMem i)) hQS
  simpa only [add_zero,P,Q] using h
#print axioms actual_spatial_cutoff_value_limit
#print axioms actual_spatial_cutoff_graph
#print axioms actual_spatial_cutoff_strong_removal
end LiebFiniteSpinSewing
