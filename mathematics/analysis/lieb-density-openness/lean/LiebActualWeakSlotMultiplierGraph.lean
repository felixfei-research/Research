import LiebActualWeakSlotApproximationClosure

/-! Actual weak one-slot scalar multiplier on arbitrary supported
physical Hilbert graph, given a bounded smooth approximating scalar
factor and square-integrable weighted physical derivative. We remove
the physical compact and bounded truncations by genuine strong graph
closure. -/
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))

theorem actual_bounded_weak_slot_graph (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F)
    (M : ℝ) (hM : 0≤M) (hBound : ∀ x,‖F.value x‖≤M)
    (j:J) (q : E→ℝ) (dq : Fin (d+1)→E→ℝ)
    (qN : ℕ→E→ℝ) (dqN : ℕ→Fin (d+1)→E→ℝ)
    (hq : Measurable q) (hB : ∀ x,0≤q x ∧ q x≤1)
    (hqN : ∀ n,Continuous (qN n)) (hBN : ∀ n x,0≤qN n x ∧ qN n x≤1)
    (hdqN : ∀ n l,Continuous (dqN n l))
    (hDer : ∀ n l z t,HasDerivAt (fun a=>qN n (l.insertNth a z)) (dqN n l (l.insertNth t z)) t)
    (L : ℕ→ℝ) (hL : ∀ n,0≤L n) (hBL : ∀ n l x,‖dqN n l x‖≤L n)
    (hD : ∀ l,MemLp (dq l) 2) (hDN : ∀ n l,MemLp (dqN n l) 2)
    (hP : ∀ᵐ x ∂volume,Tendsto (fun n=>qN n x) atTop (𝓝 (q x)))
    (hDS : ∀ l,Tendsto (fun n=>∫ x,(dqN n l x-dq l x)^2) atTop (𝓝 0))
    (hWeighted : ∀ i,MemLp (fun x=>actualSlotMultiplierJet dq j i x • F.value x) 2) :
    ActualConfigDirichletGraph Ω (fun x=>q (x j) • F.value x)
      (fun i x=>q (x j) • F.jet i x+actualSlotMultiplierJet dq j i x • F.value x) := by
  let R (n:ℕ) : ℝ := (n:ℝ)+1
  have hR n : 0<R n := by unfold R; positivity
  have hRL : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  choose G hG hGv hGj hGs using fun n=>actual_spatial_cutoff_graph Ω F hF (R n) (hR n)
  have hGB n x : ‖(G n).value x‖≤M := by
    rw [hGv n,norm_smul,Real.norm_of_nonneg (actual_spatial_cutoff_bounds (R n) x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (actual_spatial_cutoff_bounds (R n) x).2).trans (hBound x)
  have hProd n := actual_compact_bounded_weak_slot_graph Ω (G n) (hG n) (R n) M hM (hGB n) (hGs n)
    j q dq qN dqN hq hB hqN hBN hdqN hDer L hL hBL hD hDN hP hDS
  have hS := actual_spatial_cutoff_strong_removal F R hR hRL
  have hvS : Tendsto (fun n=>∫ x,‖(G n).value x-F.value x‖^2) atTop (𝓝 0) := by
    simpa only [hGv] using hS.1
  have hjS (i:I) : Tendsto (fun n=>∫ x,‖(G n).jet i x-F.jet i x‖^2) atTop (𝓝 0) := by
    simpa only [hGj] using hS.2 i
  exact actual_weak_slot_graph_approximation_closure Ω F G q dq j hq hB
    (fun n=>actualSpatialCutoff (R n)) (fun n=>(actual_spatial_cutoff_smooth (R n)).continuous.aestronglyMeasurable)
    (fun n=>actual_spatial_cutoff_bounds (R n)) (Eventually.of_forall fun x=>actual_spatial_cutoff_value_limit R hRL x)
    (fun n x=>congrFun (hGv n) x) hvS hjS hWeighted hProd

theorem actual_weak_slot_multiplier_graph (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F)
    (j:J) (q : E→ℝ) (dq : Fin (d+1)→E→ℝ)
    (qN : ℕ→E→ℝ) (dqN : ℕ→Fin (d+1)→E→ℝ)
    (hq : Measurable q) (hB : ∀ x,0≤q x ∧ q x≤1)
    (hqN : ∀ n,Continuous (qN n)) (hBN : ∀ n x,0≤qN n x ∧ qN n x≤1)
    (hdqN : ∀ n l,Continuous (dqN n l))
    (hDer : ∀ n l z t,HasDerivAt (fun a=>qN n (l.insertNth a z)) (dqN n l (l.insertNth t z)) t)
    (L : ℕ→ℝ) (hL : ∀ n,0≤L n) (hBL : ∀ n l x,‖dqN n l x‖≤L n)
    (hD : ∀ l,MemLp (dq l) 2) (hDN : ∀ n l,MemLp (dqN n l) 2)
    (hP : ∀ᵐ x ∂volume,Tendsto (fun n=>qN n x) atTop (𝓝 (q x)))
    (hDS : ∀ l,Tendsto (fun n=>∫ x,(dqN n l x-dq l x)^2) atTop (𝓝 0))
    (hWeighted : ∀ i,MemLp (fun x=>actualSlotMultiplierJet dq j i x • F.value x) 2) :
    ActualConfigDirichletGraph Ω (fun x=>q (x j) • F.value x)
      (fun i x=>q (x j) • F.jet i x+actualSlotMultiplierJet dq j i x • F.value x) := by
  let ε (n:ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε n : 0<ε n := by unfold ε; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hG hGv hGj using fun n=>actual_saturation_graph Ω F hF (ε n) (hε n)
  let c n x := actualSaturationCoeff (ε n) (F.value x)
  have hcM n : AEStronglyMeasurable (c n) volume := by
    have hM : AEStronglyMeasurable (fun x=>Real.sqrt (1+ε n*‖F.value x‖^2)) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul (F.valueMem.aestronglyMeasurable.norm.pow 2)))
    exact hM.aemeasurable.inv.aestronglyMeasurable
  have hcB n x : 0≤c n x ∧ c n x≤1 := ⟨(actual_saturation_coeff_bounds (ε n) (hε n) _).1.le,(actual_saturation_coeff_bounds (ε n) (hε n) _).2.1⟩
  have hv n x : (G n).value x=c n x • F.value x := by rw [hGv n]; rfl
  have huw n (i:I) : MemLp (fun x=>actualSlotMultiplierJet dq j i x • (G n).value x) 2 := by
    have h := actual_Hilbert_multiplier_memLp (c n) (fun x=>actualSlotMultiplierJet dq j i x • F.value x)
      (hcM n) (hWeighted i) 1 (fun x=>by rw [Real.norm_of_nonneg (hcB n x).1]; exact (hcB n x).2)
    simpa only [hv,smul_smul,mul_comm] using h
  have hBound n x : ‖(G n).value x‖≤(Real.sqrt (ε n))⁻¹ := by
    rw [hGv n]
    exact (actual_saturation_bounds (ε n) (hε n) _).2
  have hGraph n := actual_bounded_weak_slot_graph Ω (G n) (hG n) ((Real.sqrt (ε n))⁻¹)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hBound n) j q dq qN dqN hq hB hqN hBN hdqN hDer L hL hBL hD hDN hP hDS (huw n)
  have hS := actual_saturation_graph_strong_removal F ε hε hεL
  have hvS : Tendsto (fun n=>∫ x,‖(G n).value x-F.value x‖^2) atTop (𝓝 0) := by
    simpa only [hGv] using hS.1
  have hjS (i:I) : Tendsto (fun n=>∫ x,‖(G n).jet i x-F.jet i x‖^2) atTop (𝓝 0) := by
    simpa only [hGj] using hS.2 i
  exact actual_weak_slot_graph_approximation_closure Ω F G q dq j hq hB c hcM hcB
    (Eventually.of_forall fun x=>actual_saturation_value_limit ε hεL (F.value x))
    hv hvS hjS hWeighted hGraph
#print axioms actual_bounded_weak_slot_graph
#print axioms actual_weak_slot_multiplier_graph
end LiebFiniteSpinSewing
