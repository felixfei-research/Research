import LiebActualPairSliceLineCost

/-! The exact pair-line estimate lifts to physical configuration Lebesgue
measure through the measure-preserving chart and actual Fubini theorem.
We also record the general tube-local squared-energy estimates used by
finite coordinate telescoping and strong Sobolev limits. -/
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
local notation "Q" => (ℝ×R)

def actualLocalTubeEnergy (ell : ℝ) (f : X→H) : ℝ :=
  ∫ x,(tubeWeight actualPhysicalConfigRadius ell x*‖f x‖)^2

theorem actual_local_energy_integrable (ell : ℝ) (f : X→H) (hf : MemLp f 2) :
    Integrable (fun x=>(tubeWeight actualPhysicalConfigRadius ell x*‖f x‖)^2) := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let S := {x : X | actualPhysicalConfigRadius x≤2*ell}
  have hS : MeasurableSet S := measurableSet_le actual_physical_radius_measurable measurable_const
  have he : (fun x=>(tubeWeight actualPhysicalConfigRadius ell x*‖f x‖)^2) =
      S.indicator (fun x=>‖f x‖^2) := by
    funext x
    by_cases hx : x∈S
    · have h : actualPhysicalConfigRadius x≤2*ell := hx
      simp [tubeWeight,h,indicator_of_mem hx]
    · have h : ¬actualPhysicalConfigRadius x≤2*ell := hx
      simp [tubeWeight,h,indicator_of_notMem hx]
  rw [he]
  exact hI.indicator hS

theorem actual_local_energy_nonnegative (ell : ℝ) (f : X→H) : 0≤actualLocalTubeEnergy ell f :=
  integral_nonneg (fun _=>sq_nonneg _)

theorem actual_local_energy_sub (ell : ℝ) (f g : X→H) (hf : MemLp f 2) (hg : MemLp g 2) :
    actualLocalTubeEnergy ell (fun x=>f x-g x)≤2*actualLocalTubeEnergy ell f+2*actualLocalTubeEnergy ell g := by
  unfold actualLocalTubeEnergy
  rw [←integral_const_mul,←integral_const_mul,←integral_add
    ((actual_local_energy_integrable ell f hf).const_mul 2) ((actual_local_energy_integrable ell g hg).const_mul 2)]
  apply integral_mono (actual_local_energy_integrable ell _ (hf.sub hg))
    (((actual_local_energy_integrable ell f hf).const_mul 2).add ((actual_local_energy_integrable ell g hg).const_mul 2))
  intro x
  let w := tubeWeight actualPhysicalConfigRadius ell x
  have hw : 0≤w := by dsimp [w]; unfold tubeWeight; split_ifs <;> norm_num
  have h := mul_le_mul_of_nonneg_left (norm_sub_le (f x) (g x)) hw
  have hSq := (sq_le_sq₀ (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr h
  change (w*‖f x-g x‖)^2≤2*(w*‖f x‖)^2+2*(w*‖g x‖)^2
  nlinarith only [hSq,sq_nonneg (w*‖f x‖-w*‖g x‖)]

theorem actual_reflection_local_energy_transport (ell : ℝ) (j : Fin (d+1)) (f : X→H) :
    actualLocalTubeEnergy ell (f ∘ actualCoordinateReflection j)=actualLocalTubeEnergy ell f := by
  unfold actualLocalTubeEnergy
  have h := (actual_coordinate_reflection_measure j).integral_comp (actualCoordinateReflection j).measurableEmbedding
    (fun x=>(tubeWeight actualPhysicalConfigRadius ell x*‖f x‖)^2)
  simpa only [Function.comp_apply,tubeWeight,actual_coordinate_reflection_radius] using h

theorem actual_pair_reflection_integrated (F : ActualPhysicalConfigApprox (n+1) d H)
    (k : ℕ) (j : Fin (d+1)) (ell : ℝ) (hℓ : 0<ell) :
    actualLocalTubeEnergy ell (fun x=>F.approx k x-F.approx k (actualCoordinateReflection j x))≤
      32*ell^2*(actualLocalTubeEnergy ell (F.approxJet k (0,j))+actualLocalTubeEnergy ell (F.approxJet k (1,j))) := by
  let f := F.approx k
  let D₁ := F.approxJet k (0,j)
  let D₂ := F.approxJet k (1,j)
  let a := fun x=>f x-f (actualCoordinateReflection j x)
  let b := fun x=>D₁ x-D₂ x
  have hf : MemLp f 2 := (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hD₁ : MemLp D₁ 2 := (F.approxJetContinuous k _).memLp_of_hasCompactSupport (F.approxJetCompact k _)
  have hD₂ : MemLp D₂ 2 := (F.approxJetContinuous k _).memLp_of_hasCompactSupport (F.approxJetCompact k _)
  have ha : MemLp a 2 := hf.sub (hf.comp_measurePreserving (actual_coordinate_reflection_measure j))
  have hb : MemLp b 2 := hD₁.sub hD₂
  let e : Q≃ᵐ X := actualPhysicalPairSlice j
  have he := actual_physical_pair_slice_measure (n:=n) j
  let A : X→ℝ := fun x=>(tubeWeight actualPhysicalConfigRadius ell x*‖a x‖)^2
  let B : X→ℝ := fun x=>(tubeWeight actualPhysicalConfigRadius ell x*‖b x‖)^2
  have hiA := (he.integrable_comp_emb e.measurableEmbedding).mpr (actual_local_energy_integrable ell a ha)
  have hiB := (he.integrable_comp_emb e.measurableEmbedding).mpr (actual_local_energy_integrable ell b hb)
  have hA := he.integral_comp e.measurableEmbedding A
  have hB := he.integral_comp e.measurableEmbedding B
  change Integrable (A ∘ e) ((volume : Measure ℝ).prod (volume : Measure R)) at hiA
  change Integrable (B ∘ e) ((volume : Measure ℝ).prod (volume : Measure R)) at hiB
  change (∫ q : Q,(A ∘ e) q ∂((volume : Measure ℝ).prod (volume : Measure R)))=∫ x,A x at hA
  change (∫ q : Q,(B ∘ e) q ∂((volume : Measure ℝ).prod (volume : Measure R)))=∫ x,B x at hB
  have hAB : (∫ x,A x)≤16*ell^2*(∫ x,B x) := by
    rw [←hA,←hB,integral_prod_symm _ hiA,integral_prod_symm _ hiB,←integral_const_mul]
    apply integral_mono_ae hiA.integral_prod_right (hiB.integral_prod_right.const_mul _)
    filter_upwards [] with r
    rcases r with ⟨c,z0,z1,y⟩
    simpa only [A,B,a,b,f,D₁,D₂,e,Function.comp_apply,actual_coordinate_reflection_chart] using
      (actual_pair_slice_line_cost F k j ell hℓ c z0 z1 y)
  change actualLocalTubeEnergy ell a≤32*ell^2*(actualLocalTubeEnergy ell D₁+actualLocalTubeEnergy ell D₂)
  refine hAB.trans ?_
  have hs := actual_local_energy_sub ell D₁ D₂ hD₁ hD₂
  change actualLocalTubeEnergy ell b≤_ at hs
  calc
    16*ell^2*(∫ x,B x)≤16*ell^2*(2*actualLocalTubeEnergy ell D₁+2*actualLocalTubeEnergy ell D₂) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _=_ := by ring
#print axioms actual_local_energy_integrable
#print axioms actual_local_energy_nonnegative
#print axioms actual_local_energy_sub
#print axioms actual_reflection_local_energy_transport
#print axioms actual_pair_reflection_integrated
end LiebFiniteSpinSewing
