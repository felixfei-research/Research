import LiebActualLemma4PartsSequential

/-! The original *initial* residual before the tube operation.
The same graph-valued finite Hilbert norm of b and all nonzero
head-kept tail words is defined also on the exact diagonal.
This is w_0, not the later tube-added residual. -/
set_option maxHeartbeats 3300000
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
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))
local notation "Q'" => {β:Q // β≠Q0}

def actualLemma4W0Graph {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn) : ActualPhysicalRootApprox d :=
  Classical.choose (actual_residual_pieces_graph Ω (actualLemma4BGraph p)
    (actual_Lemma4_B_supported p) (fun β:Q'=>actualLemma4UGraph hs p (actualHeadWord β.val))
    (fun β=>actual_Lemma4_U_supported hs p (actualHeadWord β.val)))

theorem actual_Lemma4_W0_graph_spec {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn) :
    ActualRootDirichletSupported Ω (actualLemma4W0Graph hs p) ∧
    (actualLemma4W0Graph hs p).f=ᵐ[volume] actualResidualPiecesValue (actualLemma4BGraph p).f
      (fun β:Q'=>(actualLemma4UGraph hs p (actualHeadWord β.val)).value) :=
  Classical.choose_spec (actual_residual_pieces_graph Ω (actualLemma4BGraph p)
    (actual_Lemma4_B_supported p) (fun β:Q'=>actualLemma4UGraph hs p (actualHeadWord β.val))
    (fun β=>actual_Lemma4_U_supported hs p (actualHeadWord β.val)))

theorem actual_Lemma4_W0_full_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) :
    Tendsto (fun n=>∫ x,((actualLemma4W0Graph hs (P n)).f x-(actualLemma4W0Graph hs p).f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((actualLemma4W0Graph hs (P n)).df j x-(actualLemma4W0Graph hs p).df j x)^2) atTop (𝓝 0) := by
  have hS:=actual_Lemma4_parts_full_strong hs P p h
  exact actual_residual_pieces_any_choice_joint Ω (fun n=>actualLemma4BGraph (P n)) (actualLemma4BGraph p)
    (fun n=>actual_Lemma4_B_supported (P n)) (actual_Lemma4_B_supported p) hS.bv hS.bj
    (fun (n:ℕ) (β:Q')=>actualLemma4UGraph hs (P n) (actualHeadWord β.val)) (fun β:Q'=>actualLemma4UGraph hs p (actualHeadWord β.val))
    (fun n β=>actual_Lemma4_U_supported hs (P n) (actualHeadWord β.val)) (fun β=>actual_Lemma4_U_supported hs p (actualHeadWord β.val))
    (fun β=>hS.uv (actualHeadWord β.val)) (fun β j=>hS.uj (actualHeadWord β.val) (0,j))
    (fun n=>actualLemma4W0Graph hs (P n)) (actualLemma4W0Graph hs p)
    (fun n=>(actual_Lemma4_W0_graph_spec hs (P n)).2) (actual_Lemma4_W0_graph_spec hs p).2

theorem actual_Lemma4_head_positive_value {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (p:D Ω sgn) (hE:0<p.energy) (β:Q) :
    (actualLemma4UGraph hs p (actualHeadWord β)).value=actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value β :=
  (actual_Lemma4_U_positive_spec hs p hE (actualHeadWord β)).1.trans (actual_head_kept_word_value _ _ _ _ _)

theorem actual_Lemma4_W0_identity {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (p:D Ω sgn) :
    ∀ᵐ x ∂volume,0≤(actualLemma4W0Graph hs p).f x ∧
      ((actualLemma4W0Graph hs p).f x)^2+actualSpinPhysicalDensity (actualLemma4UGraph hs p (actualHeadWord Q0)).value x=(p.t.f x)^2 := by
  let W:=actualLemma4W0Graph hs p
  let b:=actualLemma4BGraph p
  let U (β:Q):=actualLemma4UGraph hs p (actualHeadWord β)
  have hW:W.f=ᵐ[volume] actualResidualPiecesValue b.f (fun β:Q'=>(U β.val).value):=(actual_Lemma4_W0_graph_spec hs p).2
  by_cases hE:0<p.energy
  · have hP:=actual_Lemma4_positive_params p hE
    have hU β : (U β).value=actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value β :=
      actual_Lemma4_head_positive_value hs p hE β
    have hb:= (actual_Lemma4_B_positive_spec p hE).2.1
    have hM β : MemLp (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value β) 2 := by
      rw [←hU β]
      exact (U β).valueMem
    have hEq:=actual_physical_initial_residual_identity p.delta p.r.f p.t.f p.F.value hP.1.le hP.2 p.rnonneg p.tnonneg p.density hM
    filter_upwards [hW,hEq] with x hx he
    refine ⟨by rw [hx];exact Real.sqrt_nonneg _,?_⟩
    change W.f x^2+actualSpinPhysicalDensity (U Q0).value x=(p.t.f x)^2
    rw [hx,actual_residual_pieces_value_sq,hb,hU Q0]
    have hs' : (∑ β∈Finset.univ.erase Q0,actualSpinPhysicalDensity
        (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value β) x)=
      ∑ β:Q',actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value β.val) x :=
      Finset.sum_subtype _ (fun β=>by simp) _
    simp_rw [hU] 
    rw [hs'] at he
    linarith only [he]
  · have hr:p.r.f=ᵐ[volume] p.t.f:=by by_contra h; exact hE ((actual_Lemma4_offdiag_iff p).mpr h)
    have hb: b=actualZeroRootApprox d:=by unfold b actualLemma4BGraph; rw [dif_neg hE]
    have hU0:(U Q0).value=p.F.value := by
      rw [(actual_Lemma4_U_diagonal_spec hs p hE (actualHeadWord Q0)).1,actual_head_word_diagonal,if_pos rfl]
      funext x; simp
    have hU (β:Q'): (U β.val).value=0 := by
      rw [(actual_Lemma4_U_diagonal_spec hs p hE (actualHeadWord β.val)).1,actual_head_word_diagonal,if_neg β.property]
      funext x; simp
    have hZero:actualResidualPiecesValue b.f (fun β:Q'=>(U β.val).value)=(fun _=>0) := by
      funext x
      simp [actualResidualPiecesValue,hb,actualZeroRootApprox,hU,actualSpinPhysicalDensity]
    filter_upwards [hW,p.density,hr] with x hx hd he
    rw [hZero] at hx
    change W.f x=0 at hx
    change 0≤W.f x ∧ W.f x^2+actualSpinPhysicalDensity (U Q0).value x=(p.t.f x)^2
    rw [hx,hU0,←hd,he]
    norm_num

theorem actual_Lemma4_W0_mass_bound {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (p:D Ω sgn) :
    (∫ x,((actualLemma4W0Graph hs p).f x)^2)≤
      ((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)+2*Real.sqrt ((N+1:ℕ):ℝ))*p.energy := by
  let C:ℝ:=((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)+2*Real.sqrt ((N+1:ℕ):ℝ))
  let W:=actualLemma4W0Graph hs p
  let U:=actualLemma4UGraph hs p (actualHeadWord Q0)
  have hW:=actual_Lemma4_W0_identity hs p
  by_cases hE:0<p.energy
  · have hP:=actual_Lemma4_positive_params p hE
    have hU:=actual_Lemma4_head_positive_value hs p hE Q0
    have hSym:=actual_spin_norm_permutation_from_law p.F.value sgn hs p.exchange
    have hM:MemLp (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value Q0) 2 := by
      rw [←hU];exact (actualLemma4UGraph hs p (actualHeadWord Q0)).valueMem
    have hI:∀ᵐ x ∂volume,(W.f x)^2+actualSpinPhysicalDensity
        (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value Q0) x=(p.t.f x)^2 := by
      filter_upwards [hW] with x hx
      exact (hU ▸ hx.2)
    refine (actual_physical_initial_residual_mass_bound p.delta p.r.f p.t.f p.F.value hP.1.le hP.2 p.rnonneg p.tnonneg
      p.r.fMeasure p.t.fMeasure p.r.fMem p.t.fMem p.F.valueMem p.density hSym (p.rmass.trans p.tmass.symm) hM W hI).trans ?_
    have h:=actual_slack_mass_rate_from_E volume p.r.f p.t.f p.energy ((N+1:ℕ):ℝ) hE.le (by positivity)
      p.rnonneg p.tnonneg p.r.fMeasure p.t.fMeasure p.r.fMem p.t.fMem p.tmass (actual_root_slack_E_bounds p.r p.t).2.2.2.1
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤((N+1:ℕ):ℝ))).trans_eq (by ring)
  · have hr:p.r.f=ᵐ[volume] p.t.f:=by by_contra h; exact hE ((actual_Lemma4_offdiag_iff p).mpr h)
    have hU:U.value=p.F.value:=by
      rw [(actual_Lemma4_U_diagonal_spec hs p hE (actualHeadWord Q0)).1,actual_head_word_diagonal,if_pos rfl]
      funext x;simp
    have h0:∀ᵐ x ∂volume,W.f x^2=0 := by
      filter_upwards [hW,p.density,hr] with x hx hd he
      change 0≤W.f x ∧ W.f x^2+actualSpinPhysicalDensity U.value x=(p.t.f x)^2 at hx
      rw [hU,←hd,he] at hx
      linarith only [hx.2]
    rw [show (∫ x,(W.f x)^2)=0 from integral_eq_zero_of_ae h0]
    rw [show p.energy=0 from actual_root_slack_E_eq_zero p.r p.t hr,mul_zero]

#print axioms actual_Lemma4_W0_graph_spec
#print axioms actual_Lemma4_W0_full_strong
#print axioms actual_Lemma4_head_positive_value
#print axioms actual_Lemma4_W0_identity
#print axioms actual_Lemma4_W0_mass_bound
end LiebFiniteSpinSewing
