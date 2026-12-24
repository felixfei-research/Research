import LiebActualLatticeEtaScaleLimit

/-! Actual joint physical localized root and Cartesian jet strong continuity. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

theorem actual_physical_lattice_root_joint_strong
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d)
    (h : ℕ→ℝ) (h0 a : ℝ) (ha : 0<a) (hLower : ∀ n,a≤h n) (hLower0 : a≤h0)
    (hT : Tendsto h atTop (𝓝 h0))
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0))
    (k : ℕ) :
    let R (n : ℕ) := actualPhysicalLatticeRoot (F n) (h n) (ha.trans_le (hLower n)) k
    let R0 := actualPhysicalLatticeRoot F0 h0 (ha.trans_le hLower0) k
    Tendsto (fun n=>∫ x,((R n).f x-R0.f x)^2) atTop (𝓝 0) ∧
      ∀ j,Tendsto (fun n=>∫ x,((R n).df j x-R0.df j x)^2) atTop (𝓝 0) := by
  let R (n : ℕ) := actualPhysicalLatticeRoot (F n) (h n) (ha.trans_le (hLower n)) k
  let R0 := actualPhysicalLatticeRoot F0 h0 (ha.trans_le hLower0) k
  let η n := actualPhysicalLatticeEta (d:=d) (h n) k
  let η0 := actualPhysicalLatticeEta (d:=d) h0 k
  let Dη n := actualPhysicalLatticeEtaJet (d:=d) (h n) k
  let Dη0 := actualPhysicalLatticeEtaJet (d:=d) h0 k
  have hPos n := ha.trans_le (hLower n)
  have hPos0 := ha.trans_le hLower0
  have hη n := (actual_physical_lattice_eta_smooth (d:=d) (h n) k).1
  have hη0 := (actual_physical_lattice_eta_smooth (d:=d) h0 k).1
  have hDη n := (actual_physical_lattice_eta_smooth (d:=d) (h n) k).2.1
  have hDη0 := (actual_physical_lattice_eta_smooth (d:=d) h0 k).2.1
  have hB (s : ℝ) (x : E) : ‖actualPhysicalLatticeEta s k x‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ((actual_physical_lattice_partition s x).1 k).1]
    exact ((actual_physical_lattice_partition s x).1 k).2
  obtain ⟨K,hK,hBound⟩ := actual_physical_lattice_eta_jet_budget (d:=d)
  let L := Real.sqrt (K*a⁻¹^2)
  have hL : 0≤L := Real.sqrt_nonneg _
  have hDB (s : ℝ) (hs : a≤s) (j : Fin (d+1)) (x : E) : ‖actualPhysicalLatticeEtaJet s k j x‖≤L := by
    have h := hBound s (ha.trans_le hs) x j {k}
    simp only [Finset.sum_singleton] at h
    have hInv := (inv_le_inv₀ (ha.trans_le hs) ha).2 hs
    have hSq := (sq_le_sq₀ (inv_nonneg.mpr (ha.trans_le hs).le) (inv_nonneg.mpr ha.le)).mpr hInv
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left hSq hK)
  have hLimit (x : E) := actual_physical_lattice_eta_scale_limit (d:=d) h h0 hPos0 hT k x
  have hMul (M : ℕ→E→ℝ) (m : E→ℝ) (G : ℕ→E→ℝ) (g : E→ℝ)
      (B : ℝ) (hB0 : 0≤B) (hM : ∀ n,Continuous (M n)) (hm : Continuous m)
      (hMbound : ∀ n x,‖M n x‖≤B) (hmbound : ∀ x,‖m x‖≤B)
      (hG : ∀ n,MemLp (G n) 2) (hg : MemLp g 2)
      (hT : Tendsto (fun n=>∫ x,(G n x-g x)^2) atTop (𝓝 0))
      (hP : ∀ x,Tendsto (fun n=>M n x) atTop (𝓝 (m x))) :
      Tendsto (fun n=>∫ x,‖M n x*G n x-m x*g x‖^2) atTop (𝓝 0) := by
    apply actual_signed_multiplier_L2_continuity volume M m G g B hB0 hMbound hmbound
      (fun n=>(hM n).aestronglyMeasurable) hm.aestronglyMeasurable (fun n=>(hG n).aestronglyMeasurable) hg.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
      (fun n=>(memLp_two_iff_integrable_sq_norm ((hG n).sub hg).aestronglyMeasurable).mp ((hG n).sub hg))
      (by simpa only [Real.norm_eq_abs,sq_abs] using hT) (Filter.Eventually.of_forall hP)
  have hF := hMul η η0 (fun n=>(F n).f) F0.f 1 zero_le_one hη hη0 (fun n=>hB (h n)) (hB h0)
    (fun n=>(F n).fMem) F0.fMem hS (fun x=>(hLimit x).1)
  refine ⟨?_,fun j=>?_⟩
  · apply (by simpa only [Real.norm_eq_abs,sq_abs] using hF : Tendsto (fun n=>∫ x,(η n x*(F n).f x-η0 x*F0.f x)^2) atTop (𝓝 0)).congr'
    filter_upwards [] with n
    change (∫ x,(η n x*(F n).f x-η0 x*F0.f x)^2)=(∫ x,((R n).f x-R0.f x)^2)
    rw [(actual_physical_lattice_root_value_jet (F n) (h n) (hPos n) k).1,
      (actual_physical_lattice_root_value_jet F0 h0 hPos0 k).1]
  · let P n x := η n x*(F n).df j x
    let p x := η0 x*F0.df j x
    let Q n x := Dη n j x*(F n).f x
    let q x := Dη0 j x*F0.f x
    have hPm n : MemLp (P n) 2 := actual_fixed_real_multiplier_memLp volume (η n) ((F n).df j) (hη n).aestronglyMeasurable ((F n).dfMem j) 1 (hB (h n))
    have hpm : MemLp p 2 := actual_fixed_real_multiplier_memLp volume η0 (F0.df j) hη0.aestronglyMeasurable (F0.dfMem j) 1 (hB h0)
    have hQm n : MemLp (Q n) 2 := actual_fixed_real_multiplier_memLp volume (Dη n j) (F n).f (hDη n j).aestronglyMeasurable (F n).fMem L (hDB (h n) (hLower n) j)
    have hqm : MemLp q 2 := actual_fixed_real_multiplier_memLp volume (Dη0 j) F0.f (hDη0 j).aestronglyMeasurable F0.fMem L (hDB h0 hLower0 j)
    have hP := hMul η η0 (fun n=>(F n).df j) (F0.df j) 1 zero_le_one hη hη0 (fun n=>hB (h n)) (hB h0)
      (fun n=>(F n).dfMem j) (F0.dfMem j) (hSd j) (fun x=>(hLimit x).1)
    have hQ := hMul (fun n=>Dη n j) (Dη0 j) (fun n=>(F n).f) F0.f L hL (fun n=>hDη n j) (hDη0 j)
      (fun n=>hDB (h n) (hLower n) j) (hDB h0 hLower0 j) (fun n=>(F n).fMem) F0.fMem hS (fun x=>(hLimit x).2 j)
    have hA := actual_L2_addition_from_strong volume P Q p q (fun n=>(hPm n).aestronglyMeasurable)
      (fun n=>(hQm n).aestronglyMeasurable) hpm.aestronglyMeasurable hqm.aestronglyMeasurable
      (fun n=>(memLp_two_iff_integrable_sq_norm (hPm n).aestronglyMeasurable).mp (hPm n))
      (fun n=>(memLp_two_iff_integrable_sq_norm (hQm n).aestronglyMeasurable).mp (hQm n))
      ((memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).mp hpm)
      ((memLp_two_iff_integrable_sq_norm hqm.aestronglyMeasurable).mp hqm) hP hQ
    apply (by simpa only [Real.norm_eq_abs,sq_abs] using hA : Tendsto (fun n=>∫ x,((P n x+Q n x)-(p x+q x))^2) atTop (𝓝 0)).congr'
    filter_upwards [] with n
    change (∫ x,((P n x+Q n x)-(p x+q x))^2)=(∫ x,((R n).df j x-R0.df j x)^2)
    rw [(actual_physical_lattice_root_value_jet (F n) (h n) (hPos n) k).2,
      (actual_physical_lattice_root_value_jet F0 h0 hPos0 k).2]

#print axioms actual_physical_lattice_root_joint_strong
end LiebFiniteSpinSewing
