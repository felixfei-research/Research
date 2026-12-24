import LiebActualSlotSmoothMultiplierGraph

/-! A bounded measurable physical slot factor with genuine bounded
smooth approximants and scalar L² derivative convergence acts on a
bounded, compactly supported physical Dirichlet graph. The new
Cartesian jet is the exact weak-product candidate, justified by the
actual strong graph closure, not just a formal pointwise derivative. -/
set_option maxHeartbeats 350000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))

theorem actual_compact_bounded_weak_slot_graph (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F)
    (R M : ℝ) (hM : 0≤M) (hBound : ∀ x,‖F.value x‖≤M)
    (hSupp : ∀ x∉actualSpatialBox R,F.value x=0)
    (j:J) (q : E→ℝ) (dq : Fin (d+1)→E→ℝ)
    (qN : ℕ→E→ℝ) (dqN : ℕ→Fin (d+1)→E→ℝ)
    (hq : Measurable q) (hB : ∀ x,0≤q x ∧ q x≤1)
    (hqN : ∀ n,Continuous (qN n)) (hBN : ∀ n x,0≤qN n x ∧ qN n x≤1)
    (hdqN : ∀ n l,Continuous (dqN n l))
    (hDer : ∀ n l z t,HasDerivAt (fun a=>qN n (l.insertNth a z)) (dqN n l (l.insertNth t z)) t)
    (L : ℕ→ℝ) (hL : ∀ n,0≤L n) (hBL : ∀ n l x,‖dqN n l x‖≤L n)
    (hD : ∀ l,MemLp (dq l) 2) (hDN : ∀ n l,MemLp (dqN n l) 2)
    (hP : ∀ᵐ x ∂volume,Tendsto (fun n=>qN n x) atTop (𝓝 (q x)))
    (hDS : ∀ l,Tendsto (fun n=>∫ x,(dqN n l x-dq l x)^2) atTop (𝓝 0)) :
    ActualConfigDirichletGraph Ω (fun x=>q (x j) • F.value x)
      (fun i x=>q (x j) • F.jet i x+actualSlotMultiplierJet dq j i x • F.value x) := by
  let A (n:ℕ) (x:X) : H := qN n (x j) • F.value x
  let A0 (x:X) : H := q (x j) • F.value x
  let P (n:ℕ) (i:I) (x:X) : H := qN n (x j) • F.jet i x
  let P0 (i:I) (x:X) : H := q (x j) • F.jet i x
  let Q (n:ℕ) (i:I) (x:X) : H := actualSlotMultiplierJet (dqN n) j i x • F.value x
  let Q0 (i:I) (x:X) : H := actualSlotMultiplierJet dq j i x • F.value x
  have hGraph n : ActualConfigDirichletGraph Ω (A n) (fun i x=>P n i x+Q n i x) :=
    actual_slot_smooth_Dirichlet_multiplier Ω F hF (qN n) (dqN n) j (hqN n) (hdqN n) (hDer n)
      1 (L n) zero_le_one (hL n) (fun x=>by rw [Real.norm_of_nonneg (hBN n x).1]; exact (hBN n x).2) (hBL n)
  have hAM : AEStronglyMeasurable (fun x:X=>q (x j)) volume := (hq.comp (measurable_pi_apply j)).aestronglyMeasurable
  have hANM n : AEStronglyMeasurable (fun x:X=>qN n (x j)) volume := ((hqN n).measurable.comp (measurable_pi_apply j)).aestronglyMeasurable
  have hPoint : ∀ᵐ x : X ∂volume,Tendsto (fun n=>qN n (x j)) atTop (𝓝 (q (x j))) :=
    (actual_particle_slot_quasiMeasurePreserving j).ae hP
  have hS (v:X→H) (hv : MemLp v 2) : Tendsto (fun n=>∫ x,‖qN n (x j) • v x-q (x j) • v x‖^2) atTop (𝓝 0) := by
    let B (n:ℕ) (x:X) := qN n (x j)
    let B0 (x:X) := q (x j)
    have hI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    have hP' : ∀ᵐ x : X ∂volume,v x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (B0 x)) :=
      hPoint.mono (fun _ hx=>Or.inr hx)
    have ht := actual_variable_bounded_product_L2_limit (volume : Measure X) B B0
      (fun x=>hB (x j)) hAM v (fun _ : ℕ=>v) (fun n x=>hBN n (x j)) hANM hv.aestronglyMeasurable
      (fun _=>hv.aestronglyMeasurable) hI (fun _=>hI)
      (fun _=>by simp) (by simp) hP'
    exact ht
  have hM0 (v:X→H) (hv : MemLp v 2) : MemLp (fun x=>q (x j) • v x) 2 :=
    actual_Hilbert_multiplier_memLp _ _ hAM hv 1 (fun x=>by rw [Real.norm_of_nonneg (hB (x j)).1]; exact (hB (x j)).2)
  have hMN (v:X→H) (hv : MemLp v 2) n : MemLp (fun x=>qN n (x j) • v x) 2 :=
    actual_Hilbert_multiplier_memLp _ _ (hANM n) hv 1 (fun x=>by rw [Real.norm_of_nonneg (hBN n (x j)).1]; exact (hBN n (x j)).2)
  have hQ (n:ℕ) (i:I) : MemLp (Q n i) 2 := by
    by_cases he : i.1=j
    · simpa only [Q,actualSlotMultiplierJet,if_pos he] using (actual_bounded_compact_slot_multiplier_L2 R M hM F.value (dqN n i.2)
        F.valueMem (hDN n i.2) hBound hSupp j).1
    · simp [Q,actualSlotMultiplierJet,he]
  have hQ0 (i:I) : MemLp (Q0 i) 2 := by
    by_cases he : i.1=j
    · simpa only [Q0,actualSlotMultiplierJet,if_pos he] using (actual_bounded_compact_slot_multiplier_L2 R M hM F.value (dq i.2)
        F.valueMem (hD i.2) hBound hSupp j).1
    · simp [Q0,actualSlotMultiplierJet,he]
  have hQS (i:I) : Tendsto (fun n=>∫ x,‖Q n i x-Q0 i x‖^2) atTop (𝓝 0) := by
    by_cases he : i.1=j
    · simpa only [Q,Q0,actualSlotMultiplierJet,if_pos he] using actual_bounded_compact_slot_multiplier_strong R M hM F.value
        (fun n=>dqN n i.2) (dq i.2) F.valueMem (fun n=>hDN n i.2) (hD i.2) hBound hSupp j (hDS i.2)
    · simp [Q,Q0,actualSlotMultiplierJet,he]
  have hEnd : ∀ i : I,Tendsto (fun n=>∫ x,‖(P n i x+Q n i x)-(P0 i x+Q0 i x)‖^2) atTop (𝓝 0) := by
    intro i
    exact actual_memLp_add_strong (fun n=>P n i) (fun n=>Q n i) (P0 i) (Q0 i)
      (hMN (F.jet i) (F.jetMem i)) (fun n=>hQ n i) (hM0 (F.jet i) (F.jetMem i)) (hQ0 i)
      (hS (F.jet i) (F.jetMem i)) (hQS i)
  change ActualConfigDirichletGraph Ω A0 (fun i x=>P0 i x+Q0 i x)
  exact actual_config_Dirichlet_graph_strong_closed Ω A (fun n i x=>P n i x+Q n i x) A0 (fun i x=>P0 i x+Q0 i x) hGraph
    (hM0 F.value F.valueMem) (fun i=>(hM0 (F.jet i) (F.jetMem i)).add (hQ0 i)) (hS F.value F.valueMem) hEnd
#print axioms actual_compact_bounded_weak_slot_graph
end LiebFiniteSpinSewing
