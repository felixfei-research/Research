import LiebActualDirichletHilbertNorm

/-! Actual smooth bounded scalar multipliers preserve compact-domain
configuration Dirichlet graphs, with literal Cartesian product jets.
This enables genuine zero-trace chamber gluing by regularization. -/
set_option maxHeartbeats 3300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
def ActualPhysicalConfigApprox.multiply (F : ActualPhysicalConfigApprox N d ℝ)
    (η : X→ℝ) (Dη : I→X→ℝ)
    (hη : Continuous η) (hDη : ∀ j,Continuous (Dη j))
    (hJet : ∀ (j : I) Y z t,HasDerivAt (fun s=>η (j.1.insertNth (j.2.insertNth s z) Y)) (Dη j (j.1.insertNth (j.2.insertNth t z) Y)) t)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hBK : ∀ x,‖η x‖≤K) (hBL : ∀ j x,‖Dη j x‖≤L) : ActualPhysicalConfigApprox N d ℝ := by
  let P (j : I) (x : X) := η x*F.jet j x
  let Q (j : I) (x : X) := Dη j x*F.value x
  let A (k : ℕ) (j : I) (x : X) := η x*F.approxJet k j x
  let B (k : ℕ) (j : I) (x : X) := Dη j x*F.approx k x
  have hFM (k) : MemLp (F.approx k) 2 :=
    (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hDFM (k j) : MemLp (F.approxJet k j) 2 :=
    (F.approxJetContinuous k j).memLp_of_hasCompactSupport (F.approxJetCompact k j)
  have hp (j) : MemLp (P j) 2 := actual_fixed_real_multiplier_memLp volume η (F.jet j) hη.aestronglyMeasurable (F.jetMem j) K hBK
  have hq (j) : MemLp (Q j) 2 := actual_fixed_real_multiplier_memLp volume (Dη j) F.value (hDη j).aestronglyMeasurable F.valueMem L (hBL j)
  have hA (k j) : MemLp (A k j) 2 := actual_fixed_real_multiplier_memLp volume η (F.approxJet k j) hη.aestronglyMeasurable (hDFM k j) K hBK
  have hB (k j) : MemLp (B k j) 2 := actual_fixed_real_multiplier_memLp volume (Dη j) (F.approx k) (hDη j).aestronglyMeasurable (hFM k) L (hBL j)
  have hS : Tendsto (fun k=>∫ x,‖F.approx k x-F.value x‖^2) atTop (𝓝 0) := by
    exact F.approxStrong
  have hSd (j) : Tendsto (fun k=>∫ x,‖F.approxJet k j x-F.jet j x‖^2) atTop (𝓝 0) := by
    exact F.approxJetStrong j
  refine {
    value := fun x=>η x*F.value x
    jet := fun j x=>P j x+Q j x
    approx := fun k x=>η x*F.approx k x
    approxJet := fun k j x=>A k j x+B k j x
    valueMem := actual_fixed_real_multiplier_memLp volume η F.value hη.aestronglyMeasurable F.valueMem K hBK
    jetMem := fun j=>(hp j).add (hq j)
    approxContinuous := fun k=>hη.mul (F.approxContinuous k)
    approxJetContinuous := fun k j=>(hη.mul (F.approxJetContinuous k j)).add ((hDη j).mul (F.approxContinuous k))
    approxCompact := fun k=>(F.approxCompact k).mul_left
    approxJetCompact := fun k j=>((F.approxJetCompact k j).mul_left (f:=η)).add ((F.approxCompact k).mul_left (f:=Dη j))
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · intro k j Y z t
    have h := (hJet j Y z t).mul (F.approxDerivative k j Y z t)
    convert h using 1
    simp only [A,B,add_comm]
  · exact actual_fixed_real_multiplier_strong volume η F.approx F.value hη.aestronglyMeasurable hFM F.valueMem K hK hBK hS
  · intro j
    have h := actual_L2_addition_from_strong volume (fun k=>A k j) (fun k=>B k j) (P j) (Q j)
      (fun k=>(hA k j).aestronglyMeasurable) (fun k=>(hB k j).aestronglyMeasurable) (hp j).aestronglyMeasurable (hq j).aestronglyMeasurable
      (fun k=>(memLp_two_iff_integrable_sq_norm (hA k j).aestronglyMeasurable).mp (hA k j))
      (fun k=>(memLp_two_iff_integrable_sq_norm (hB k j).aestronglyMeasurable).mp (hB k j))
      ((memLp_two_iff_integrable_sq_norm (hp j).aestronglyMeasurable).mp (hp j))
      ((memLp_two_iff_integrable_sq_norm (hq j).aestronglyMeasurable).mp (hq j))
      (actual_fixed_real_multiplier_strong volume η (fun k=>F.approxJet k j) (F.jet j) hη.aestronglyMeasurable (fun k=>hDFM k j) (F.jetMem j) K hK hBK (hSd j))
      (actual_fixed_real_multiplier_strong volume (Dη j) F.approx F.value (hDη j).aestronglyMeasurable hFM F.valueMem L hL (hBL j) hS)
    exact h


theorem actual_config_Dirichlet_multiplier (Ω : Set X)
    (v : X→ℝ) (w : I→X→ℝ) (hF : ActualConfigDirichletGraph Ω v w)
    (η : X→ℝ) (Dη : I→X→ℝ) (hη : Continuous η) (hDη : ∀ i,Continuous (Dη i))
    (hJet : ∀ (i : I) Y z t,HasDerivAt (fun s=>η (i.1.insertNth (i.2.insertNth s z) Y))
      (Dη i (i.1.insertNth (i.2.insertNth t z) Y)) t)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hBK : ∀ x,‖η x‖≤K) (hBL : ∀ i x,‖Dη i x‖≤L) :
    ActualConfigDirichletGraph Ω (fun x=>η x*v x) (fun i x=>η x*w i x+Dη i x*v x) := by
  obtain ⟨F,hv,hw,hSupp⟩ := hF
  let G := F.multiply η Dη hη hDη hJet K L hK hL hBK hBL
  refine ⟨G,?_,?_,?_⟩
  · funext x
    change η x*F.value x=η x*v x
    rw [hv]
  · funext i x
    change η x*F.jet i x+Dη i x*F.value x=η x*w i x+Dη i x*v x
    rw [hv,hw]
  · intro n
    obtain ⟨S,hS,hSub,hZero⟩ := hSupp n
    refine ⟨S,hS,hSub,fun x hx=>?_⟩
    have hz := hZero x hx
    constructor
    · change η x*F.approx n x=0
      rw [hz.1,mul_zero]
    · intro i
      change η x*F.approxJet n i x+Dη i x*F.approx n x=0
      rw [hz.1,hz.2 i,mul_zero,mul_zero,add_zero]

#print axioms ActualPhysicalConfigApprox.multiply
#print axioms actual_config_Dirichlet_multiplier
end LiebFiniteSpinSewing
