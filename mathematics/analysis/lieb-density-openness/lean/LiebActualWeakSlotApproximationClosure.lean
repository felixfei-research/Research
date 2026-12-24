import LiebActualBoundedCompactWeakSlotGraph

/-! Closure of a physical weak slot multiplier along strong
configuration-graph approximants that are bounded scalar multiples
of the original wavefunction. This preserves the possibly very
unbounded scalar derivative term by its actual weighted L² norm. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))

theorem actual_weak_slot_graph_approximation_closure (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (G : ℕ→ActualPhysicalConfigApprox N d H)
    (q : E→ℝ) (dq : Fin (d+1)→E→ℝ) (j:J)
    (hq : Measurable q) (hqB : ∀ x,0≤q x ∧ q x≤1)
    (c : ℕ→X→ℝ) (hcM : ∀ n,AEStronglyMeasurable (c n) volume)
    (hcB : ∀ n x,0≤c n x ∧ c n x≤1)
    (hcL : ∀ᵐ x ∂volume,Tendsto (fun n=>c n x) atTop (𝓝 1))
    (hG : ∀ n x,(G n).value x=c n x • F.value x)
    (hGS : Tendsto (fun n=>∫ x,‖(G n).value x-F.value x‖^2) atTop (𝓝 0))
    (hGJ : ∀ i,Tendsto (fun n=>∫ x,‖(G n).jet i x-F.jet i x‖^2) atTop (𝓝 0))
    (hWeighted : ∀ i,MemLp (fun x=>actualSlotMultiplierJet dq j i x • F.value x) 2)
    (hg : ∀ n,ActualConfigDirichletGraph Ω (fun x=>q (x j) • (G n).value x)
      (fun i x=>q (x j) • (G n).jet i x+actualSlotMultiplierJet dq j i x • (G n).value x)) :
    ActualConfigDirichletGraph Ω (fun x=>q (x j) • F.value x)
      (fun i x=>q (x j) • F.jet i x+actualSlotMultiplierJet dq j i x • F.value x) := by
  let A n x := q (x j) • (G n).value x
  let A0 x := q (x j) • F.value x
  let P n i x := q (x j) • (G n).jet i x
  let P0 i x := q (x j) • F.jet i x
  let Q n i x := actualSlotMultiplierJet dq j i x • (G n).value x
  let Q0 i x := actualSlotMultiplierJet dq j i x • F.value x
  have hM : AEStronglyMeasurable (fun x:X=>q (x j)) volume := (hq.comp (measurable_pi_apply j)).aestronglyMeasurable
  have hB (x:X) : ‖q (x j)‖≤1 := by rw [Real.norm_of_nonneg (hqB _).1]; exact (hqB _).2
  have hAL : Tendsto (fun n=>∫ x,‖A n x-A0 x‖^2) atTop (𝓝 0) :=
    actual_Hilbert_multiplier_strong (fun x:X=>q (x j)) (fun n=>(G n).value) F.value hM
      (fun n=>(G n).valueMem) F.valueMem 1 zero_le_one hB hGS
  have hPL (i:I) : Tendsto (fun n=>∫ x,‖P n i x-P0 i x‖^2) atTop (𝓝 0) :=
    actual_Hilbert_multiplier_strong (fun x:X=>q (x j)) (fun n=>(G n).jet i) (F.jet i) hM
      (fun n=>(G n).jetMem i) (F.jetMem i) 1 zero_le_one hB (hGJ i)
  have hQEq (n:ℕ) (i:I) (x:X) : Q n i x=c n x • Q0 i x := by
    simp only [Q,Q0,hG,smul_smul,mul_comm]
  have hQL (i:I) : Tendsto (fun n=>∫ x,‖Q n i x-Q0 i x‖^2) atTop (𝓝 0) := by
    let v := Q0 i
    have hv := hWeighted i
    have hI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    have ht := actual_variable_bounded_product_L2_limit (volume : Measure X) c (fun _=>1)
      (fun _=>⟨zero_le_one,le_rfl⟩) aestronglyMeasurable_const v (fun _ : ℕ=>v) hcB hcM
      hv.aestronglyMeasurable (fun _=>hv.aestronglyMeasurable) hI (fun _=>hI)
      (fun _=>by simp) (by simp) (hcL.mono fun _ hx=>Or.inr hx)
    simpa only [v,one_smul,←hQEq] using ht
  have hP n (i:I) : MemLp (P n i) 2 := actual_Hilbert_multiplier_memLp _ _ hM ((G n).jetMem i) 1 hB
  have hP0 (i:I) : MemLp (P0 i) 2 := actual_Hilbert_multiplier_memLp _ _ hM (F.jetMem i) 1 hB
  have hQ n (i:I) : MemLp (Q n i) 2 := by
    have h := actual_Hilbert_multiplier_memLp (c n) (Q0 i) (hcM n) (hWeighted i) 1
      (fun x=>by rw [Real.norm_of_nonneg (hcB n x).1]; exact (hcB n x).2)
    simpa only [←hQEq] using h
  have hEnd (i:I) : Tendsto (fun n=>∫ x,‖(P n i x+Q n i x)-(P0 i x+Q0 i x)‖^2) atTop (𝓝 0) :=
    actual_memLp_add_strong (fun n=>P n i) (fun n=>Q n i) (P0 i) (Q0 i)
      (fun n=>hP n i) (fun n=>hQ n i) (hP0 i) (hWeighted i) (hPL i) (hQL i)
  change ActualConfigDirichletGraph Ω A0 (fun i x=>P0 i x+Q0 i x)
  exact actual_config_Dirichlet_graph_strong_closed Ω A (fun n i x=>P n i x+Q n i x) A0 (fun i x=>P0 i x+Q0 i x) hg
    (actual_Hilbert_multiplier_memLp _ _ hM F.valueMem 1 hB) (fun i=>(hP0 i).add (hWeighted i)) hAL hEnd
#print axioms actual_weak_slot_graph_approximation_closure
end LiebFiniteSpinSewing
