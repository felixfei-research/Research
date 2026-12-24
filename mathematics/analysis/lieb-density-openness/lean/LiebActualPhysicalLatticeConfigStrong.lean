import LiebActualPhysicalLatticeComponentBudget

/-! The actual normalized physical determinant configuration
family is strongly continuous in the full countable component
L² energies; actual spatial tail control supplies uniformity. -/
set_option maxHeartbeats 3800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_physical_lattice_config_summable (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) :
    let G k := actualPhysicalLatticeConfig N F h hh k
    Summable (fun k=>∫ x,((G k).value x)^2) ∧
      ∀ i : I,Summable (fun k=>∫ x,((G k).jet i x)^2) := by
  let G k := actualPhysicalLatticeConfig N F h hh k
  let A := actualPhysicalLatticeTailHead d h 0
  let energy (k : ℕ) := (∫ x,((G k).value x)^2)+(∑ i : I,∫ x,((G k).jet i x)^2)
  have hE (k : ℕ) : 0≤energy k := add_nonneg (integral_nonneg fun _=>sq_nonneg _) (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _)
  obtain ⟨C,hC,hB⟩ := actual_physical_lattice_component_tail_budget (d:=d) (N:=N) h hh
  have hS : Summable energy := by
    apply summable_of_sum_le (c:=(∑ k∈A,energy k)+C*actualRootTailEnergy F 0) hE
    intro B
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f:=energy) (s:=B∩A) (t:=A) Finset.inter_subset_right (fun k _ _=>hE k)
    have h2 := hB F h le_rfl 0 (B\A) (fun i hi=>(Finset.mem_sdiff.mp hi).2)
    have hSp := Finset.sum_inter_add_sum_diff B A energy
    change (∑ k∈B\A,energy k)≤_ at h2
    linarith only [h1,h2,hSp]
  refine ⟨hS.of_nonneg_of_le (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun k=>le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _)),fun i=>?_⟩
  apply hS.of_nonneg_of_le (fun _=>integral_nonneg fun _=>sq_nonneg _)
  intro k
  have hb := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : I=>∫ x,((G k).jet j x)^2)
    (fun j _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)
  exact hb.trans (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _))

theorem actual_physical_lattice_config_measurable (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) (k : ℕ) :
    let G := actualPhysicalLatticeConfig N F h hh k
    Measurable G.value ∧ ∀ i : I,Measurable (G.jet i) := by
  unfold actualPhysicalLatticeConfig
  cases he:actualPhysicalLatticeHarriman F h hh k with
  | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig]; exact measurable_const
  | some H => exact actual_harriman_physical_input_measurable H

theorem actual_scalar_Lp_energy {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S→ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x,(f x)^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [pow_two]

theorem actual_physical_lattice_config_joint_strong
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d) (h : ℕ→ℝ) (h0 a : ℝ)
    (ha : 0<a) (hLower : ∀ n,a≤h n) (hLower0 : a≤h0)
    (hT : Tendsto h atTop (𝓝 h0))
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0)) :
    let G n k := actualPhysicalLatticeConfig N (F n) (h n) (ha.trans_le (hLower n)) k
    let G0 k := actualPhysicalLatticeConfig N F0 h0 (ha.trans_le hLower0) k
    Tendsto (fun n=>∑' k,∫ x,((G n k).value x-(G0 k).value x)^2) atTop (𝓝 0) ∧
      ∀ i : I,Tendsto (fun n=>∑' k,∫ x,((G n k).jet i x-(G0 k).jet i x)^2) atTop (𝓝 0) := by
  let G n k := actualPhysicalLatticeConfig N (F n) (h n) (ha.trans_le (hLower n)) k
  let G0 k := actualPhysicalLatticeConfig N F0 h0 (ha.trans_le hLower0) k
  have hPoint k := actual_physical_lattice_root_joint_strong F F0 h h0 a ha hLower hLower0 hT hS hSd k
  have hEach k := actual_canonical_optional_Harriman_strong (N:=N)
    (fun n=>actualPhysicalLatticeRoot (F n) (h n) (ha.trans_le (hLower n)) k)
    (actualPhysicalLatticeRoot F0 h0 (ha.trans_le hLower0) k) (hPoint k).1 (hPoint k).2
  obtain ⟨C,hC,hB⟩ := actual_physical_lattice_component_tail_budget (N:=N) (d:=d) a ha
  have hU := actual_root_tail_energy_uniform F F0 hS hSd
  have hTail : ∀ ε>0,∃ A : Finset ℕ,∀ᶠ n in atTop,∀ B : Finset ℕ,
      (∀ k∈B,k∉A)→
        (∑ k∈B,((∫ x,((G n k).value x)^2)+∑ j : I,∫ x,((G n k).jet j x)^2))<ε ∧
        (∑ k∈B,((∫ x,((G0 k).value x)^2)+∑ j : I,∫ x,((G0 k).jet j x)^2))<ε := by
    intro ε hε
    obtain ⟨k,hk⟩ := hU (ε/C) (div_pos hε hC)
    refine ⟨actualPhysicalLatticeTailHead d a k,?_⟩
    filter_upwards [hk] with n hn B hOut
    exact ⟨(hB (F n) (h n) (hLower n) k B hOut).trans_lt (by
      have h := mul_lt_mul_of_pos_left hn.1 hC
      rwa [mul_div_cancel₀ _ hC.ne'] at h),
      (hB F0 h0 hLower0 k B hOut).trans_lt (by
      have h := mul_lt_mul_of_pos_left hn.2 hC
      rwa [mul_div_cancel₀ _ hC.ne'] at h)⟩
  have hExtract
      (v : ℕ→ℕ→X→ℝ) (v0 : ℕ→X→ℝ)
      (hv : ∀ n k,MemLp (v n k) 2) (hv0 : ∀ k,MemLp (v0 k) 2)
      (hs : ∀ n,Summable (fun k=>∫ x,(v n k x)^2)) (hs0 : Summable (fun k=>∫ x,(v0 k x)^2))
      (hPt : ∀ k,Tendsto (fun n=>∫ x,(v n k x-v0 k x)^2) atTop (𝓝 0))
      (hTailV : ∀ ε>0,∃ A : Finset ℕ,∀ᶠ n in atTop,∀ B : Finset ℕ,(∀ k∈B,k∉A)→
        (∑ k∈B,∫ x,(v n k x)^2)<ε ∧ (∑ k∈B,∫ x,(v0 k x)^2)<ε) :
      Tendsto (fun n=>∑' k,∫ x,(v n k x-v0 k x)^2) atTop (𝓝 0) := by
    let D n k := (hv n k).toLp (v n k)
    let D0 k := (hv0 k).toLp (v0 k)
    have hD n : Summable (fun k=>‖D n k‖^2) := by
      simp_rw [D,actual_scalar_Lp_energy]
      exact hs n
    have hD0 : Summable (fun k=>‖D0 k‖^2) := by
      simp_rw [D0,actual_scalar_Lp_energy]
      exact hs0
    have hDp k : Tendsto (fun n=>D n k) atTop (𝓝 (D0 k)) :=
      actual_toLp_strong_from_squared_integral volume (fun n=>v n k) (v0 k) (fun n=>hv n k) (hv0 k)
        (by simpa only [Real.norm_eq_abs,sq_abs] using hPt k)
    have hDt : ∀ ε>0,∃ A : Finset ℕ,∀ᶠ n in atTop,∀ B : Finset ℕ,(∀ k∈B,k∉A)→
      (∑ k∈B,‖D n k‖^2)<ε ∧ (∑ k∈B,‖D0 k‖^2)<ε := by
      simp_rw [D,D0,actual_scalar_Lp_energy]
      exact hTailV
    have h := (actual_countable_filler_strong_from_uniform_tails D D0 hD hD0 hDp hDt).2
    apply h.congr'
    filter_upwards [] with n
    apply tsum_congr
    intro k
    simpa only [D,D0,Real.norm_eq_abs,sq_abs] using actual_toLp_squared_difference volume (v n k) (v0 k) (hv n k) (hv0 k)
  have hs n := actual_physical_lattice_config_summable (N:=N) (F n) (h n) (ha.trans_le (hLower n))
  have hs0 := actual_physical_lattice_config_summable (N:=N) F0 h0 (ha.trans_le hLower0)
  refine ⟨hExtract (fun n k=>(G n k).value) (fun k=>(G0 k).value)
    (fun n k=>(G n k).valueMem) (fun k=>(G0 k).valueMem) (fun n=>(hs n).1) hs0.1
    (fun k=>(hEach k).1) ?_,fun i=>hExtract (fun n k=>(G n k).jet i) (fun k=>(G0 k).jet i)
      (fun n k=>(G n k).jetMem i) (fun k=>(G0 k).jetMem i) (fun n=>(hs n).2 i) (hs0.2 i)
      (fun k=>(hEach k).2 i) ?_⟩
  · intro ε hε
    obtain ⟨A,hA⟩ := hTail ε hε
    refine ⟨A,?_⟩
    filter_upwards [hA] with n hn B hOut
    exact ⟨(Finset.sum_le_sum (fun k _=>le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _))).trans_lt (hn B hOut).1,
      (Finset.sum_le_sum (fun k _=>le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _))).trans_lt (hn B hOut).2⟩
  · intro ε hε
    obtain ⟨A,hA⟩ := hTail ε hε
    refine ⟨A,?_⟩
    filter_upwards [hA] with n hn B hOut
    have hj n k : (∫ x,((G n k).jet i x)^2)≤
        (∫ x,((G n k).value x)^2)+(∑ j : I,∫ x,((G n k).jet j x)^2) :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : I=>∫ x,((G n k).jet j x)^2)
        (fun j _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _))
    have hj0 k : (∫ x,((G0 k).jet i x)^2)≤
        (∫ x,((G0 k).value x)^2)+(∑ j : I,∫ x,((G0 k).jet j x)^2) :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : I=>∫ x,((G0 k).jet j x)^2)
        (fun j _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _))
    exact ⟨(Finset.sum_le_sum (fun k _=>hj n k)).trans_lt (hn B hOut).1,
      (Finset.sum_le_sum (fun k _=>hj0 k)).trans_lt (hn B hOut).2⟩

#print axioms actual_physical_lattice_config_summable
#print axioms actual_physical_lattice_config_measurable
#print axioms actual_scalar_Lp_energy
#print axioms actual_physical_lattice_config_joint_strong
end LiebFiniteSpinSewing
