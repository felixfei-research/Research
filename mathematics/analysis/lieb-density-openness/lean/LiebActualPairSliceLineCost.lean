import LiebActualPairSliceDerivatives

/-! Actual projected configuration fields along each relative pair line have
compact support and square-integrable derivatives. Their exact physical
tube slice is the symmetric interval in the one-dimensional reflection
estimate, or is empty. -/
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "Y" => (Fin n→E)
local notation "Z" => (Fin d→ℝ)
local notation "R" => (ℝ×(Z×(Z×Y)))

theorem actual_pair_line_continuous (j : Fin (d+1)) (c : ℝ) (z0 z1 : Z) (y : Y) :
    Continuous (fun t=>actualPhysicalPairSlice j (t,c,z0,z1,y)) := by
  simp_rw [actual_physical_pair_slice_apply]
  exact (actual_pair_insertion_continuous j z0 z1 y).comp
    ((continuous_const.add continuous_id).prodMk (continuous_const.sub continuous_id))

theorem actual_pair_line_coordinate (j : Fin (d+1)) (c : ℝ) (z0 z1 : Z) (y : Y) (t : ℝ) :
    ((actualPhysicalPairSlice j (t,c,z0,z1,y)) 0 j-(actualPhysicalPairSlice j (t,c,z0,z1,y)) 1 j)/2=t := by
  rw [actual_physical_pair_slice_apply]
  change (((j.insertNth (c/2+t) z0 : E) j)-((j.insertNth (c/2-t) z1 : E) j))/2=t
  simp only [Fin.insertNth_apply_same]
  ring

theorem actual_pair_line_compact (j : Fin (d+1)) (c : ℝ) (z0 z1 : Z) (y : Y)
    (f : X→H) (hf : HasCompactSupport f) :
    HasCompactSupport (fun t=>f (actualPhysicalPairSlice j (t,c,z0,z1,y))) := by
  let p : X→ℝ := fun x=>(x 0 j-x 1 j)/2
  have hp : Continuous p := (((continuous_apply j).comp (continuous_apply 0)).sub
    ((continuous_apply j).comp (continuous_apply 1))).div_const 2
  refine HasCompactSupport.intro (hf.image hp) ?_
  intro t ht
  by_contra hn
  have hm : actualPhysicalPairSlice j (t,c,z0,z1,y)∈tsupport f := subset_tsupport f hn
  apply ht
  exact ⟨_,hm,actual_pair_line_coordinate j c z0 z1 y t⟩

theorem actual_pair_slice_line_cost (F : ActualPhysicalConfigApprox (n+1) d H)
    (k : ℕ) (j : Fin (d+1)) (ell : ℝ) (hℓ : 0<ell) (c : ℝ) (z0 z1 : Z) (y : Y) :
    let x t := actualPhysicalPairSlice j (t,c,z0,z1,y)
    (∫ t,(tubeWeight actualPhysicalConfigRadius ell (x t)*
      ‖F.approx k (x t)-F.approx k (x (-t))‖)^2)≤
      16*ell^2*(∫ t,(tubeWeight actualPhysicalConfigRadius ell (x t)*
        ‖F.approxJet k (0,j) (x t)-F.approxJet k (1,j) (x t)‖)^2) := by
  let x t := actualPhysicalPairSlice j (t,c,z0,z1,y)
  let f t := F.approx k (x t)
  let D t := F.approxJet k (0,j) (x t)-F.approxJet k (1,j) (x t)
  let b := actualPhysicalRadiusSq (x 0)
  let a := Real.sqrt ((4*ell^2-b)/2)
  have hxc := actual_pair_line_continuous j c z0 z1 y
  have hfc : Continuous f := (F.approxContinuous k).comp hxc
  have hdc : Continuous D := ((F.approxJetContinuous k (0,j)).comp hxc).sub ((F.approxJetContinuous k (1,j)).comp hxc)
  have hdk : HasCompactSupport D :=
    (actual_pair_line_compact j c z0 z1 y _ (F.approxJetCompact k (0,j))).sub
      (actual_pair_line_compact j c z0 z1 y _ (F.approxJetCompact k (1,j)))
  have hdM : MemLp D 2 := hdc.memLp_of_hasCompactSupport hdk
  have hd t : HasDerivAt f (D t) t := actual_pair_slice_graph_derivative F k j c z0 z1 y t
  change (∫ t,(tubeWeight actualPhysicalConfigRadius ell (x t)*‖f t-f (-t)‖)^2)≤
    16*ell^2*(∫ t,(tubeWeight actualPhysicalConfigRadius ell (x t)*‖D t‖)^2)
  by_cases hb : b≤4*ell^2
  · have hW (t : ℝ) : tubeWeight actualPhysicalConfigRadius ell (x t)=(Icc (-a) a).indicator (fun _=>1) t := by
      have hI := actual_pair_slice_tube_interval j ell hℓ c z0 z1 y t
      change actualPhysicalConfigRadius (x t)≤2*ell ↔ b≤4*ell^2 ∧ t∈Icc (-a) a at hI
      by_cases ht : t∈Icc (-a) a
      · rw [tubeWeight,if_pos (hI.mpr ⟨hb,ht⟩),indicator_of_mem ht]
      · rw [tubeWeight,if_neg (fun h=>ht (hI.mp h).2),indicator_of_notMem ht]
    have hEq (g : ℝ→H) : (∫ t,(tubeWeight actualPhysicalConfigRadius ell (x t)*‖g t‖)^2)=∫ t in Icc (-a) a,‖g t‖^2 := by
      rw [←integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [hW]
      by_cases ht : t∈Icc (-a) a <;> simp [ht]
    rw [hEq (fun t=>f t-f (-t)),hEq D]
    have hA := actual_pair_slice_halfwidth_bound j ell hℓ c z0 z1 y
    change a≤2*ell at hA
    have ha : 0≤a := Real.sqrt_nonneg _
    have hR := actual_reflection_line_integrated f D hfc hdM hd a ha
    refine hR.trans ?_
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _=>sq_nonneg _))
    nlinarith only [(sq_le_sq₀ ha (by positivity : 0≤2*ell)).mpr hA]
  · have hW (t : ℝ) : tubeWeight actualPhysicalConfigRadius ell (x t)=0 := by
      have hI := actual_pair_slice_tube_interval j ell hℓ c z0 z1 y t
      change actualPhysicalConfigRadius (x t)≤2*ell ↔ b≤4*ell^2 ∧ t∈Icc (-a) a at hI
      rw [tubeWeight,if_neg (fun h=>hb (hI.mp h).1)]
    simp_rw [hW,zero_mul,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero,mul_zero]
    exact le_rfl

#print axioms actual_pair_line_continuous
#print axioms actual_pair_line_coordinate
#print axioms actual_pair_line_compact
#print axioms actual_pair_slice_line_cost
end LiebFiniteSpinSewing
