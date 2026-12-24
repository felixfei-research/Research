import LiebActualPhysicalTubeAngleJet

/-! Bounded real scalar multipliers with continuous bounded actual Cartesian
jets preserve the compact-domain strong Sobolev graph of a general physical
Hilbert-valued field. This is the actual product rule for the finite-spin
tube, not a scalar-only surrogate. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_Hilbert_multiplier_memLp (M : X→ℝ) (f : X→H)
    (hM : AEStronglyMeasurable M volume) (hf : MemLp f 2) (K : ℝ) (hK : ∀ x,‖M x‖≤K) :
    MemLp (fun x=>M x • f x) 2 := by
  apply hf.of_le_mul (hM.smul hf.aestronglyMeasurable) (c:=K)
  filter_upwards [] with x
  change ‖M x • f x‖≤K*‖f x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

theorem actual_Hilbert_multiplier_strong (M : X→ℝ)
    (F : ℕ→X→H) (f : X→H) (hM : AEStronglyMeasurable M volume)
    (hF : ∀ n,MemLp (F n) 2) (hf : MemLp f 2)
    (K : ℝ) (hK : 0≤K) (hBound : ∀ x,‖M x‖≤K)
    (hS : Tendsto (fun n=>∫ x,‖F n x-f x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖M x • F n x-M x • f x‖^2) atTop (𝓝 0) := by
  have hI n := (memLp_two_iff_integrable_sq_norm ((hF n).sub hf).aestronglyMeasurable).mp ((hF n).sub hf)
  have hP n := actual_Hilbert_multiplier_memLp M (F n) hM (hF n) K hBound
  have hp := actual_Hilbert_multiplier_memLp M f hM hf K hBound
  have hIP n := (memLp_two_iff_integrable_sq_norm ((hP n).sub hp).aestronglyMeasurable).mp ((hP n).sub hp)
  have hB n : (∫ x,‖M x • F n x-M x • f x‖^2)≤K^2*(∫ x,‖F n x-f x‖^2) := by
    rw [←integral_const_mul]
    apply integral_mono (hIP n) ((hI n).const_mul _)
    intro x
    change ‖M x • F n x-M x • f x‖^2≤K^2*‖F n x-f x‖^2
    rw [←smul_sub,norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hK).mpr (hBound x)) (sq_nonneg _)
  have hL : Tendsto (fun n=>K^2*(∫ x,‖F n x-f x‖^2)) atTop (𝓝 0) := by
    simpa using hS.const_mul (K^2)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hB hL

def ActualPhysicalConfigApprox.smulFunction (F : ActualPhysicalConfigApprox N d H)
    (η : X→ℝ) (Dη : I→X→ℝ)
    (hη : Continuous η) (hDη : ∀ j,Continuous (Dη j))
    (hJet : ∀ (j : I) Y z t,HasDerivAt (fun s=>η (j.1.insertNth (j.2.insertNth s z) Y))
      (Dη j (j.1.insertNth (j.2.insertNth t z) Y)) t)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hBK : ∀ x,‖η x‖≤K) (hBL : ∀ j x,‖Dη j x‖≤L) : ActualPhysicalConfigApprox N d H := by
  let P (j : I) (x : X) := η x • F.jet j x
  let Q (j : I) (x : X) := Dη j x • F.value x
  let A (k : ℕ) (j : I) (x : X) := η x • F.approxJet k j x
  let B (k : ℕ) (j : I) (x : X) := Dη j x • F.approx k x
  have hFM (k : ℕ) : MemLp (F.approx k) 2 :=
    (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hDFM (k j) : MemLp (F.approxJet k j) 2 :=
    (F.approxJetContinuous k j).memLp_of_hasCompactSupport (F.approxJetCompact k j)
  have hp (j) : MemLp (P j) 2 := actual_Hilbert_multiplier_memLp η (F.jet j) hη.aestronglyMeasurable (F.jetMem j) K hBK
  have hq (j) : MemLp (Q j) 2 := actual_Hilbert_multiplier_memLp (Dη j) F.value (hDη j).aestronglyMeasurable F.valueMem L (hBL j)
  have hA (k j) : MemLp (A k j) 2 := actual_Hilbert_multiplier_memLp η (F.approxJet k j) hη.aestronglyMeasurable (hDFM k j) K hBK
  have hB (k j) : MemLp (B k j) 2 := actual_Hilbert_multiplier_memLp (Dη j) (F.approx k) (hDη j).aestronglyMeasurable (hFM k) L (hBL j)
  refine {
    value := fun x=>η x • F.value x
    jet := fun j x=>P j x+Q j x
    approx := fun k x=>η x • F.approx k x
    approxJet := fun k j x=>A k j x+B k j x
    valueMem := actual_Hilbert_multiplier_memLp η F.value hη.aestronglyMeasurable F.valueMem K hBK
    jetMem := fun j=>(hp j).add (hq j)
    approxContinuous := fun k=>hη.smul (F.approxContinuous k)
    approxJetContinuous := fun k j=>(hη.smul (F.approxJetContinuous k j)).add ((hDη j).smul (F.approxContinuous k))
    approxCompact := fun k=>(F.approxCompact k).smul_left
    approxJetCompact := fun k j=>((F.approxJetCompact k j).smul_left (f:=η)).add ((F.approxCompact k).smul_left (f:=Dη j))
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · intro k j Y z t
    have h := (hJet j Y z t).smul (F.approxDerivative k j Y z t)
    convert h using 1
  · exact actual_Hilbert_multiplier_strong η F.approx F.value hη.aestronglyMeasurable hFM F.valueMem K hK hBK F.approxStrong
  · intro j
    exact actual_memLp_add_strong _ _ _ _ (fun k=>hA k j) (fun k=>hB k j) (hp j) (hq j)
      (actual_Hilbert_multiplier_strong η (fun k=>F.approxJet k j) (F.jet j) hη.aestronglyMeasurable (fun k=>hDFM k j) (F.jetMem j) K hK hBK (F.approxJetStrong j))
      (actual_Hilbert_multiplier_strong (Dη j) F.approx F.value (hDη j).aestronglyMeasurable hFM F.valueMem L hL (hBL j) F.approxStrong)

theorem actual_Hilbert_smooth_Dirichlet_multiplier (Ω : Set X) (hΩ : IsOpen Ω)
    (v : X→H) (w : I→X→H) (hF : ActualConfigSmoothDirichletGraph Ω v w)
    (η : X→ℝ) (Dη : I→X→ℝ) (hη : Continuous η) (hDη : ∀ i,Continuous (Dη i))
    (hJet : ∀ (i : I) Y z t,HasDerivAt (fun s=>η (i.1.insertNth (i.2.insertNth s z) Y))
      (Dη i (i.1.insertNth (i.2.insertNth t z) Y)) t)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hBK : ∀ x,‖η x‖≤K) (hBL : ∀ i x,‖Dη i x‖≤L) :
    ActualConfigSmoothDirichletGraph Ω (fun x=>η x • v x) (fun i x=>η x • w i x+Dη i x • v x) := by
  obtain ⟨F,rfl,rfl,hSupp,-,-⟩ := hF
  let G := F.smulFunction η Dη hη hDη hJet K L hK hL hBK hBL
  apply (actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mp
  refine ⟨G,rfl,rfl,?_⟩
  intro n
  obtain ⟨S,hS,hSub,hZero⟩ := hSupp n
  refine ⟨S,hS,hSub,fun x hx=>?_⟩
  have hz := hZero x hx
  change η x • F.approx n x=0 ∧ ∀ i,η x • F.approxJet n i x+Dη i x • F.approx n x=0
  exact ⟨by rw [hz.1,smul_zero],fun i=>by rw [hz.1,hz.2 i,smul_zero,smul_zero,add_zero]⟩

#print axioms actual_Hilbert_multiplier_memLp
#print axioms actual_Hilbert_multiplier_strong
#print axioms ActualPhysicalConfigApprox.smulFunction
#print axioms actual_Hilbert_smooth_Dirichlet_multiplier
end LiebFiniteSpinSewing
