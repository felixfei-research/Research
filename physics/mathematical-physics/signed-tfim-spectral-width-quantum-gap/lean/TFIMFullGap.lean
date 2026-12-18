import TFIMMeshDecay
namespace SignedTFIM
open Filter Set
open scoped Topology Matrix

noncomputable def meshIntervals (t : ℝ) (n : ℕ) : ℕ := ⌊t/(trotterδ n)⌋₊+1

theorem meshIntervals_time_approx (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => (meshIntervals t n : ℝ)*trotterδ n) atTop (𝓝 t) := by
  have hu : Tendsto trotterδ atTop (𝓝 (0:ℝ)) :=
    trotterδ_to_zero_right.mono_right nhdsWithin_le_nhds
  have hUpper : Tendsto (fun n => t+trotterδ n) atTop (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun n => ?_) (fun n => ?_)
  · have hd := trotterδ_pos n
    have H := (Nat.lt_floor_add_one (t/trotterδ n)).le
    have H' := mul_le_mul_of_nonneg_right H hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at H'
    simpa only [meshIntervals,Nat.cast_add,Nat.cast_one] using H'
  · have hd := trotterδ_pos n
    have H := Nat.floor_le (div_nonneg ht hd.le)
    have H' := mul_le_mul_of_nonneg_right (add_le_add_right H 1) hd.le
    simp only [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at H'
    simpa only [meshIntervals,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using H'

theorem meshIntervals_shorter_time (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t ≤ s) :
    Tendsto (fun n => ((min (meshIntervals t n) (meshIntervals s n) : ℕ) : ℝ)*trotterδ n) atTop (𝓝 t) := by
  have hMono (n : ℕ) : meshIntervals t n ≤ meshIntervals s n :=
    Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right h (trotterδ_pos n).le)) _
  convert meshIntervals_time_approx t ht using 1
  funext n
  exact congrArg (fun a : ℕ => (a:ℝ)*trotterδ n) (min_eq_left (hMono n))

set_option maxHeartbeats 1200000 in
theorem matrixTFIM_connectedGibbs_decay
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B)
    (F : (N → Bool) → ℝ) (E : ℝ) :
    ∃ K ≥ 0, ∀ t ≥ 0, ∀ β ≥ 2*t,
      |matrixConnectedGibbs (tfimMatrix J h B) E F t β| ≤ K*Real.exp (-γ*t) := by
  obtain ⟨K,hK,hEvent⟩ := actualTFIM_eventual_trotter_decay J hJ B h hw γ hγ hg F E
  refine ⟨K,hK,?_⟩
  intro t ht β hβ
  have hb : 0 ≤ β-t := by linarith
  let m := meshIntervals (β-t)
  let n := meshIntervals t
  have hm := meshIntervals_time_approx (β-t) hb
  have hn := meshIntervals_time_approx t ht
  have hNum := matrixTrotter_trace_insertions_limit (tfimMatrix J h B)
    (transverseGenerator B) (spatialGenerator J h+E • 1) (tfimMatrix_hermitian J h B)
    E (transverse_add_spatial J h B E) F trotterδ m n t β trotterδ_to_zero_right hm hn
  have hShort := meshIntervals_shorter_time t (β-t) ht hb (by linarith)
  have hPower : Tendsto (fun k => K*Real.exp (-γ*(↑(min (m k) (n k)):ℝ)*trotterδ k))
      atTop (𝓝 (K*Real.exp (-γ*t))) := by
    have hh := (tendsto_const_nhds (x := -γ)).mul hShort
    have hE := Real.continuous_exp.continuousAt.tendsto.comp hh
    convert (tendsto_const_nhds (x := K)).mul hE using 1
    funext k
    change K*Real.exp (-γ*(↑(min (m k) (n k)):ℝ)*trotterδ k) =
      K*Real.exp (-γ*((↑(min (n k) (m k)):ℝ)*trotterδ k))
    rw [min_comm (m k) (n k),mul_assoc]
  refine le_of_tendsto_of_tendsto hNum.abs hPower ?_
  filter_upwards [trotterδ_to_zero_right.eventually hEvent] with k hk
  let a := ⌊(β-t)/trotterδ k⌋₊
  let b := ⌊t/trotterδ k⌋₊
  exact hk a b

set_option maxHeartbeats 1000000 in
theorem signedTFIM_sharp_quantum_lower_gap {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B) :
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, ∀ j ≠ i₀, sharpRate J hJ B ≤ ha.eigenvalues j-ha.eigenvalues i₀ := by
  have hη : 0 < leastField B := (interactionWidth_nonneg J hJ).trans_lt hw
  have hB (i : N) : 0 < B i := hη.trans_le (leastField_le B i)
  have hG : 0 < sharpRate J hJ B := by
    unfold sharpRate
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hη (sub_pos.mpr hw)))
  apply tfim_sharp_quantum_gap_from_matrix_decay J hJ h B hB hw
  dsimp only
  intro i₀ hi₀ γ hg F
  let γ' := max γ 0
  have hγ' : 0 ≤ γ' := le_max_right _ _
  have hg' : γ' < sharpRate J hJ B := max_lt hg hG
  obtain ⟨K,hK,H⟩ := matrixTFIM_connectedGibbs_decay J hJ B h hw γ' hγ' hg' F
    ((tfimMatrix_hermitian J h B).eigenvalues i₀)
  refine ⟨K,fun t ht β hβ => ?_⟩
  refine (le_abs_self _).trans ((H t ht β hβ).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) ht

#print axioms signedTFIM_sharp_quantum_lower_gap
end SignedTFIM
