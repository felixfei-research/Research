import LiebActualLemma4CanonicalParts

/-! A single all-slot and scalar-slack graph map is jointly strong
at positive slack, at vanishing slack, and across arbitrary mixed
sequences. The same graph choices are used at every input. -/
set_option maxHeartbeats 3800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "D" => ActualLemma4Input (s:=s) (K:=K)

structure ActualLemma4Strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (P:ℕ→D Ω sgn) (p:D Ω sgn) : Prop where
  fv : Tendsto (fun n=>∫ x,‖(P n).F.value x-p.F.value x‖^2) atTop (𝓝 0)
  fj : ∀ i,Tendsto (fun n=>∫ x,‖(P n).F.jet i x-p.F.jet i x‖^2) atTop (𝓝 0)
  rv : Tendsto (fun n=>∫ x,((P n).r.f x-p.r.f x)^2) atTop (𝓝 0)
  rj : ∀ j,Tendsto (fun n=>∫ x,((P n).r.df j x-p.r.df j x)^2) atTop (𝓝 0)
  tv : Tendsto (fun n=>∫ x,((P n).t.f x-p.t.f x)^2) atTop (𝓝 0)
  tj : ∀ j,Tendsto (fun n=>∫ x,((P n).t.df j x-p.t.df j x)^2) atTop (𝓝 0)

theorem actual_Lemma4_input_energy_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (P:ℕ→D Ω sgn) (p:D Ω sgn)
    (h:ActualLemma4Strong P p) : Tendsto (fun n=>(P n).energy) atTop (𝓝 p.energy) :=
  actual_root_slack_E_joint_continuity (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg p.tnonneg h.rv h.tv h.rj h.tj

theorem actual_Lemma4_strong_subsequence {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (P:ℕ→D Ω sgn) (p:D Ω sgn)
    (h:ActualLemma4Strong P p) (f:ℕ→ℕ) (hf:Tendsto f atTop atTop) :
    ActualLemma4Strong (fun n=>P (f n)) p :=
  ⟨h.fv.comp hf,fun i=>(h.fj i).comp hf,h.rv.comp hf,fun j=>(h.rj j).comp hf,h.tv.comp hf,fun j=>(h.tj j).comp hf⟩

structure ActualLemma4PartsStrong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) : Prop where
  uv : ∀ α:J→Fin 2,Tendsto (fun n=>∫ x,‖(actualLemma4UGraph hs (P n) α).value x-(actualLemma4UGraph hs p α).value x‖^2) atTop (𝓝 0)
  uj : ∀ (α:J→Fin 2) i,Tendsto (fun n=>∫ x,‖(actualLemma4UGraph hs (P n) α).jet i x-(actualLemma4UGraph hs p α).jet i x‖^2) atTop (𝓝 0)
  bv : Tendsto (fun n=>∫ x,((actualLemma4BGraph (P n)).f x-(actualLemma4BGraph p).f x)^2) atTop (𝓝 0)
  bj : ∀ j,Tendsto (fun n=>∫ x,((actualLemma4BGraph (P n)).df j x-(actualLemma4BGraph p).df j x)^2) atTop (𝓝 0)

theorem actual_Lemma4_parts_positive_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) (hE:∀ n,0<(P n).energy) (hE0:0<p.energy) :
    ActualLemma4PartsStrong hs P p := by
  obtain ⟨⟨ε,hε,hε0,hδ0,hδn⟩,_,hD,_⟩ := actual_root_positive_slack_scales_joint
    (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg)
    p.rnonneg p.tnonneg (fun n=>(actual_Lemma4_offdiag_iff (P n)).mp (hE n)) ((actual_Lemma4_offdiag_iff p).mp hE0)
    h.rv h.tv h.rj h.tj
  have hUG (α:J→Fin 2) := actual_all_slot_joint_Dirichlet_graph (actualPhysicalProductDomain N Ω)
    (fun n=>(P n).F) p.F (fun n=>(P n).Fdom) p.Fdom (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t
    (fun n=>(P n).delta) p.delta ε hε hD hδn ⟨hε0,hδ0⟩
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg p.tnonneg h.rv h.tv
    (fun n=>(P n).density) p.density h.fv h.fj h.rj h.tj sgn hs (fun n=>(P n).exchange) p.exchange α
  have hB:=actual_slack_B_joint_Dirichlet_graph Ω (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t
    (fun n=>⟨(P n).rdom,(P n).tdom⟩) ⟨p.rdom,p.tdom⟩
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg p.tnonneg (fun n=>(P n).delta) p.delta ε hε hD hδn ⟨hε0,hδ0⟩ h.rv h.tv h.rj h.tj
  obtain ⟨B,B0,hBn,hB0,hBv,hBj⟩:=hB
  have hBV n := (actual_Lemma4_B_positive_spec (P n) (hE n)).2.1.trans (hBn n).2.1.symm
  have hBV0 := (actual_Lemma4_B_positive_spec p hE0).2.1.trans hB0.2.1.symm
  have hBJ n := (actual_Lemma4_B_positive_spec (P n) (hE n)).2.2.trans (hBn n).2.2.symm
  have hBJ0 := (actual_Lemma4_B_positive_spec p hE0).2.2.trans hB0.2.2.symm
  refine ⟨?_,?_,by simpa only [hBV,hBV0] using hBv,fun j=>by simpa only [hBJ,hBJ0] using hBj j⟩
  · intro α
    obtain ⟨U,U0,hUn,hU0,hV,hJ⟩ := hUG α
    have hv n := (actual_Lemma4_U_positive_spec hs (P n) (hE n) α).1.trans (hUn n).2.1.symm
    have hv0 := (actual_Lemma4_U_positive_spec hs p hE0 α).1.trans hU0.2.1.symm
    simpa only [hv,hv0] using hV
  · intro α i
    obtain ⟨U,U0,hUn,hU0,hV,hJ⟩ := hUG α
    have hj n := (actual_Lemma4_U_positive_spec hs (P n) (hE n) α).2.1.trans (hUn n).2.2.symm
    have hj0 := (actual_Lemma4_U_positive_spec hs p hE0 α).2.1.trans hU0.2.2.symm
    simpa only [hj,hj0] using hJ i

theorem actual_Lemma4_parts_positive_to_diagonal {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) (hE:∀ n,0<(P n).energy) (hE0:¬0<p.energy) :
    ActualLemma4PartsStrong hs P p := by
  have he:p.r.f=ᵐ[volume] p.t.f:=by
    by_contra hh
    exact hE0 ((actual_Lemma4_offdiag_iff p).mpr hh)
  have hTv : Tendsto (fun n=>∫ x,((P n).t.f x-p.r.f x)^2) atTop (𝓝 0) := by
    apply h.tv.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hTj j : Tendsto (fun n=>∫ x,((P n).t.df j x-p.r.df j x)^2) atTop (𝓝 0) := by
    apply (h.tj j).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [he,actual_root_equality_jet_locality p.r p.t j] with x hx hy
    rw [hy hx]
  have hOff n := (actual_Lemma4_offdiag_iff (P n)).mp (hE n)
  have hUG α:=actual_slack_diagonal_all_slot_Dirichlet_graph (actualPhysicalProductDomain N Ω)
    (fun n=>(P n).F) p.F (fun n=>(P n).Fdom) (fun n=>(P n).r) (fun n=>(P n).t) p.r hOff
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg h.rv hTv h.rj hTj
    (fun n=>(P n).density) p.density h.fv h.fj sgn hs (fun n=>(P n).exchange) p.exchange α
  obtain ⟨B,hBn,hBm,hBs,hBg⟩:=actual_slack_diagonal_constructed_B_graph Ω
    (fun n=>(P n).r) (fun n=>(P n).t) p.r (fun n=>⟨(P n).rdom,(P n).tdom⟩)
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg hOff ((N+1:ℕ):ℝ) (by positivity)
    (fun n=>(P n).tmass) h.rv hTv h.rj hTj
  have hz:p.energy=0:=actual_root_slack_E_eq_zero p.r p.t he
  have hET := actual_Lemma4_input_energy_strong P p h
  rw [hz] at hET
  have hBM := squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg ((B n).f x)) hBm
    (by simpa only [mul_zero] using hET.const_mul (((N+1:ℕ):ℝ)+2*Real.sqrt ((N+1:ℕ):ℝ)))
  have hBG (j:Fin (d+1)) : Tendsto (fun n=>∫ x,((B n).df j x)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun n=>Finset.single_le_sum
      (f:=fun k:Fin (d+1)=>∫ x,((B n).df k x)^2) (fun _ _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ j)) hBg
  have hbv n := (actual_Lemma4_B_positive_spec (P n) (hE n)).2.1.trans (hBn n).2.1.symm
  have hbj n := (actual_Lemma4_B_positive_spec (P n) (hE n)).2.2.trans (hBn n).2.2.symm
  have hb0 : actualLemma4BGraph p=actualZeroRootApprox d := by unfold actualLemma4BGraph; rw [dif_neg hE0]
  refine ⟨?_,?_,by simpa only [hbv,hb0,actualZeroRootApprox,sub_zero] using hBM,
    fun j=>by simpa only [hbj,hb0,actualZeroRootApprox,sub_zero] using hBG j⟩
  · intro α
    obtain ⟨U,hUn,hV,hJ⟩:=hUG α
    have hv n := (actual_Lemma4_U_positive_spec hs (P n) (hE n) α).1.trans (hUn n).2.1.symm
    simpa only [hv,(actual_Lemma4_U_diagonal_spec hs p hE0 α).1] using hV
  · intro α i
    obtain ⟨U,hUn,hV,hJ⟩:=hUG α
    have hj n := (actual_Lemma4_U_positive_spec hs (P n) (hE n) α).2.1.trans (hUn n).2.2.symm
    simpa only [hj,(actual_Lemma4_U_diagonal_spec hs p hE0 α).2.1] using hJ i

theorem actual_Lemma4_parts_diagonal_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) (hE:∀ n,¬0<(P n).energy) (hE0:¬0<p.energy) :
    ActualLemma4PartsStrong hs P p := by
  have hB n:actualLemma4BGraph (P n)=actualZeroRootApprox d:=by unfold actualLemma4BGraph; rw [dif_neg (hE n)]
  have hB0:actualLemma4BGraph p=actualZeroRootApprox d:=by unfold actualLemma4BGraph; rw [dif_neg hE0]
  refine ⟨?_,?_,by simp [hB,hB0,actualZeroRootApprox],fun j=>by simp [hB,hB0,actualZeroRootApprox]⟩
  · intro α
    simp only [(actual_Lemma4_U_diagonal_spec hs (P _) (hE _) α).1,(actual_Lemma4_U_diagonal_spec hs p hE0 α).1]
    by_cases hα:α=(fun _=>0)
    · simpa only [actualDiagonalWord,hα,if_true,one_smul] using h.fv
    · simp [actualDiagonalWord,hα]
  · intro α i
    simp only [(actual_Lemma4_U_diagonal_spec hs (P _) (hE _) α).2.1,(actual_Lemma4_U_diagonal_spec hs p hE0 α).2.1]
    by_cases hα:α=(fun _=>0)
    · simpa only [actualDiagonalWord,hα,if_true,one_smul] using h.fj i
    · simp [actualDiagonalWord,hα]

theorem actual_Lemma4_parts_subsequence_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) (ns:ℕ→ℕ) (hns:Tendsto ns atTop atTop) :
    ∃ ms:ℕ→ℕ,Tendsto ms atTop atTop ∧ ActualLemma4PartsStrong hs (fun n=>P (ns (ms n))) p := by
  obtain ⟨ms,hms,hB⟩:=actual_boolean_branch_subsequence (fun n=>0<(P (ns n)).energy)
  let Q n:=P (ns (ms n))
  have hQ:=actual_Lemma4_strong_subsequence P p h (fun n=>ns (ms n)) (hns.comp hms)
  refine ⟨ms,hms,?_⟩
  rcases hB with hp|hn
  · by_cases h0:0<p.energy
    · exact actual_Lemma4_parts_positive_strong hs Q p hQ hp h0
    · exact actual_Lemma4_parts_positive_to_diagonal hs Q p hQ hp h0
  · have h0:¬0<p.energy:=by
      intro hpos
      obtain ⟨n,hn'⟩:=Filter.eventually_atTop.mp ((actual_Lemma4_input_energy_strong Q p hQ).eventually (Ioi_mem_nhds hpos))
      exact hn n (hn' n le_rfl)
    exact actual_Lemma4_parts_diagonal_strong hs Q p hQ hn h0

theorem actual_Lemma4_parts_full_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) : ActualLemma4PartsStrong hs P p := by
  constructor
  · intro α;apply tendsto_of_subseq_tendsto;intro ns hns
    obtain ⟨ms,hms,hS⟩:=actual_Lemma4_parts_subsequence_strong hs P p h ns hns
    exact ⟨ms,hS.uv α⟩
  · intro α i;apply tendsto_of_subseq_tendsto;intro ns hns
    obtain ⟨ms,hms,hS⟩:=actual_Lemma4_parts_subsequence_strong hs P p h ns hns
    exact ⟨ms,hS.uj α i⟩
  · apply tendsto_of_subseq_tendsto;intro ns hns
    obtain ⟨ms,hms,hS⟩:=actual_Lemma4_parts_subsequence_strong hs P p h ns hns
    exact ⟨ms,hS.bv⟩
  · intro j;apply tendsto_of_subseq_tendsto;intro ns hns
    obtain ⟨ms,hms,hS⟩:=actual_Lemma4_parts_subsequence_strong hs P p h ns hns
    exact ⟨ms,hS.bj j⟩

#print axioms actual_Lemma4_input_energy_strong
#print axioms actual_Lemma4_strong_subsequence
#print axioms actual_Lemma4_parts_positive_strong
#print axioms actual_Lemma4_parts_positive_to_diagonal
#print axioms actual_Lemma4_parts_diagonal_strong
#print axioms actual_Lemma4_parts_subsequence_strong
#print axioms actual_Lemma4_parts_full_strong
end LiebFiniteSpinSewing
