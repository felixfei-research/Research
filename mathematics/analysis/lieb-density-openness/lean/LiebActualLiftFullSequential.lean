import LiebActualLiftSequentialDiagonal

/-! Glue both branches of the same actual canonical lift. Every
sequence of valid inputs may interleave exactly diagonal and
off-diagonal members. The result is joint strong convergence in
the entire actual finite-spin Cartesian graph, with no additional
uniform slack, radius or residue assumptions. -/
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "J" => Fin (m+2)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre (m+1) s K
local notation "D" => ActualDensityLiftInput (m:=m) (s:=s) (K:=K)

theorem actual_boolean_branch_subsequence (C : ℕ→Prop) :
    ∃ ms : ℕ→ℕ,Tendsto ms atTop atTop ∧ ((∀ n,C (ms n)) ∨ (∀ n,¬C (ms n))) := by
  classical
  by_cases h : ∀ n,∃ k,n≤k ∧ C k
  · choose f hf hC using h
    have hT : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
    exact ⟨f,hT,Or.inl hC⟩
  · push_neg at h
    obtain ⟨k,hk⟩ := h
    refine ⟨fun n=>k+n,tendsto_atTop_mono (fun n=>Nat.le_add_left n k) tendsto_id,Or.inr ?_⟩
    intro n
    exact hk (k+n) (Nat.le_add_right k n)

theorem actual_lift_nonpositive_limit_of_diagonal_seq {Ω : Set E}
    (P : ℕ→D Ω) (p : D Ω) (h : ActualDensityLiftStrong P p)
    (hE : ∀ n,¬0<(P n).energy) : p.r.f=ᵐ[volume] p.t.f := by
  by_contra hp
  have hpos := (actual_lift_input_off_diagonal_iff p).mpr hp
  have hT := actual_lift_input_energy_strong P p h
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp (hT.eventually (Ioi_mem_nhds hpos))
  exact hE n (hn n le_rfl)

theorem actual_canonical_lift_subsequence_branch_strong {Ω : Set E} (hΩ : IsOpen Ω)
    (P : ℕ→D Ω) (p : D Ω) (h : ActualDensityLiftStrong P p)
    (ns : ℕ→ℕ) (hns : Tendsto ns atTop atTop) (u : K) (hu : ‖u‖=1) :
    ∃ ms : ℕ→ℕ,Tendsto ms atTop atTop ∧
      Tendsto (fun n=>∫ x,‖actualCanonicalLiftWave hΩ (P (ns (ms n))) u x-actualCanonicalLiftWave hΩ p u x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖actualCanonicalLiftJet hΩ (P (ns (ms n))) u hu i x-actualCanonicalLiftJet hΩ p u hu i x‖^2) atTop (𝓝 0) := by
  obtain ⟨ms,hms,hB⟩ := actual_boolean_branch_subsequence (fun n=>0<(P (ns n)).energy)
  let ix n := ns (ms n)
  let Q n := P (ix n)
  have hi : Tendsto ix atTop atTop := hns.comp hms
  have hQ := actual_lift_input_strong_subsequence P p h ix hi
  refine ⟨ms,hms,?_⟩
  rcases hB with hp|hn
  · by_cases h0 : 0<p.energy
    · exact actual_canonical_lift_offdiag_positive_strong hΩ Q p hQ hp h0 u hu
    · have he : p.r.f=ᵐ[volume] p.t.f := by
        by_contra hh
        exact h0 ((actual_lift_input_off_diagonal_iff p).mpr hh)
      exact actual_canonical_lift_offdiag_to_diagonal_strong hΩ Q p hQ hp he u hu
  · have he := actual_lift_nonpositive_limit_of_diagonal_seq Q p hQ hn
    have hEq n : (Q n).r.f=ᵐ[volume] (Q n).t.f := by
      by_contra hh
      exact hn n ((actual_lift_input_off_diagonal_iff (Q n)).mpr hh)
    exact actual_canonical_lift_diagonal_sequence_strong hΩ Q p hQ hEq he u hu

theorem actual_canonical_lift_full_sequential_strong {Ω : Set E} (hΩ : IsOpen Ω)
    (P : ℕ→D Ω) (p : D Ω) (h : ActualDensityLiftStrong P p)
    (u : K) (hu : ‖u‖=1) :
    Tendsto (fun n=>∫ x,‖actualCanonicalLiftWave hΩ (P n) u x-actualCanonicalLiftWave hΩ p u x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualCanonicalLiftJet hΩ (P n) u hu i x-actualCanonicalLiftJet hΩ p u hu i x‖^2) atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hS,_⟩ := actual_canonical_lift_subsequence_branch_strong hΩ P p h ns hns u hu
    exact ⟨ms,hS⟩
  · intro i
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,_,hJ⟩ := actual_canonical_lift_subsequence_branch_strong hΩ P p h ns hns u hu
    exact ⟨ms,hJ i⟩

#print axioms actual_boolean_branch_subsequence
#print axioms actual_lift_nonpositive_limit_of_diagonal_seq
#print axioms actual_canonical_lift_subsequence_branch_strong
#print axioms actual_canonical_lift_full_sequential_strong
end LiebFiniteSpinSewing
