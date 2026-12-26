import LondonActualGlobalLogcellIMS
import LondonActualUniformNeutralDefectBudgetReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {S J I:Type*}[Fintype S][DecidableEq S][Fintype J][DecidableEq J][Fintype I][DecidableEq I]

lemma london_local_shell_outside {ℓ:ℝ}(hℓ:0<ℓ)(x:E)(hx:3*ℓ/4≤‖x‖):londonIMSLocalShell ℓ x=0:=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  have H:1/10≤‖x‖^2/(5*ℓ^2):=(le_div_iff₀ (by positivity)).2 (by nlinarith only [pow_le_pow_left₀ (show 0≤3*ℓ/4 by positivity) hx 2,sq_nonneg ℓ])
  unfold londonIMSLocalShell;rw [hdout _ H];simp

/-- Uniform shell bound is independent of the number of nuclei because
at most one separated radial cell contributes at each physical point. -/
theorem actual_london_global_shell_bound (b:OrthonormalBasis I ℝ E)(y:S→E)(ℓ:S→ℝ)(hℓ:∀i,0<ℓ i)
    (hsep:∀i j,i≠j→ℓ i+ℓ j≤dist (y i) (y j))(d:ℝ)(hd:0≤d)(hB:∀i,32*Real.pi^2/(ℓ i)^2≤d):
    Measurable (londonLiteralShell b (londonGlobalIMS y ℓ):E→ℝ)∧
    (∀x:E,0≤londonLiteralShell b (londonGlobalIMS y ℓ) x ∧ londonLiteralShell b (londonGlobalIMS y ℓ) x≤d):=by
  have hL(i:S):=actual_london_local_shell_properties b (hℓ i)
  refine ⟨(london_literal_shell_continuous b (londonGlobalIMS y ℓ) (actual_london_global_logcell_cutoffs y ℓ hℓ hsep).1).measurable,?_⟩
  intro x
  rw [actual_london_global_logcell_shell b y ℓ hℓ hsep]
  refine ⟨Finset.sum_nonneg (fun i _=>(hL i).2.2.1 _ |>.1),?_⟩
  by_cases hx:∃i:S,‖x-y i‖<3*ℓ i/4
  · obtain ⟨i,hi⟩:=hx
    rw [Finset.sum_eq_single i]
    · exact ((hL i).2.2.1 (x-y i)).2.trans (hB i)
    · intro k _ hk
      exact london_local_shell_outside (hℓ k) _ (london_global_ims_other_outside y ℓ hℓ hsep x i k hk hi)
    · simp
  · have h0(i:S):londonIMSLocalShell (ℓ i) (x-y i)=0:=london_local_shell_outside (hℓ i) _ (le_of_not_gt (fun h=>hx ⟨i,h⟩))
    simp only [h0,Finset.sum_const_zero];exact hd

def londonAssignmentOrigin (y:S→E)(home:J→Option S)(j:J):E:=(home j).elim 0 y

lemma london_assignment_origin_samehome (y:S→E)(home:J→Option S)(j k:J)(h:home j=home k):
    londonAssignmentOrigin y home j=londonAssignmentOrigin y home k:=by unfold londonAssignmentOrigin;rw [h]

/-- Exact localized-shell readout on nonzero assignment waves: an
atomic electron sees just its own radial shell; exterior electrons
retain the actual global shell, which has the same uniform bound. -/
theorem actual_london_assignment_shell_readout (b:OrthonormalBasis I ℝ E)(y:S→E)(ℓ:S→ℝ)(hℓ:∀i,0<ℓ i)
    (hsep:∀i j,i≠j→ℓ i+ℓ j≤dist (y i) (y j))(home:J→Option S)(q:J→E)
    (h:∀j, londonGlobalIMS y ℓ (home j) (q j)≠0):
    (∀j:S,∀k:J,home k=some j→‖q k-y j‖<3*ℓ j/4 ∧
      londonLiteralShell b (londonGlobalIMS y ℓ) (q k)=londonIMSLocalShell (ℓ j) (q k-y j))∧
    (∀k:J,home k=none→∀j:S,ℓ j/2<‖q k-y j‖):=by
  have hG:=actual_london_global_logcell_cutoffs y ℓ hℓ hsep
  constructor
  · intro j k hk
    have H:‖q k-y j‖<3*ℓ j/4:=lt_of_not_ge (fun H=>h k (hk.symm ▸ hG.2.2.1 j (q k) H))
    refine ⟨H,?_⟩
    rw [actual_london_global_logcell_shell b y ℓ hℓ hsep]
    rw [Finset.sum_eq_single j]
    · intro i _ hi;exact london_local_shell_outside (hℓ i) _ (london_global_ims_other_outside y ℓ hℓ hsep (q k) j i hi H)
    · simp
  · intro k hk j
    exact lt_of_not_ge (fun H=>h k (hk.symm ▸ hG.2.2.2 j (q k) H))

/-- Transport the concrete support geometry to the actual relabeled
translated assignment. Every true nucleus-assigned electron lies
in the strict atomic ball, and every exterior electron is far from
all nuclei. These are the hypotheses needed by R54--59. -/
theorem actual_london_rebased_assignment_geometry {A:Type*}[Fintype A][DecidableEq A]
    (b:OrthonormalBasis I ℝ E)(y:S→E)(ℓ:S→ℝ)(hℓ:∀i,0<ℓ i)
    (hsep:∀i j,i≠j→ℓ i+ℓ j≤dist (y i) (y j))(home:J→Option S)(e:A≃J)
    (Ψ:(J→E)→(J→Fin 2)→ℂ)(q:A→E)(σ:A→Fin 2)
    (h:londonRebasedWave e (londonAssignmentOrigin y home) (londonSpinfulLocalized (londonGlobalIMS y ℓ) home Ψ) q σ≠0):
    (∀i:A,∀j:S,home (e i)=some j→‖q i‖<3*ℓ j/4 ∧
      londonLiteralShell b (londonGlobalIMS y ℓ) ((londonAssignmentRebase e (londonAssignmentOrigin y home) q) (e i))=londonIMSLocalShell (ℓ j) (q i))∧
    (∀i:A,home (e i)=none→∀j:S,ℓ j/2<‖q i-y j‖):=by
  let a:=londonAssignmentOrigin y home
  let x:=londonAssignmentRebase e a q
  have hSupp:=actual_london_localized_support (londonGlobalIMS y ℓ) home Ψ x (londonRebasedSpin e σ) h
  have H:=actual_london_assignment_shell_readout b y ℓ hℓ hsep home x hSupp
  have hEq(i:A)(j:S)(hj:home (e i)=some j):x (e i)-y j=q i:=by
    unfold x a;rw [london_assignment_rebase_apply,e.symm_apply_apply]
    unfold londonAssignmentOrigin;rw [hj];simp
  refine ⟨?_,?_⟩
  · intro i j hj
    have HH:=H.1 j (e i) hj
    rw [hEq i j hj] at HH
    exact HH
  · intro i hi j
    have HH:=H.2 (e i) hi j
    have Hx:x (e i)=q i:=by
      unfold x a;rw [london_assignment_rebase_apply,e.symm_apply_apply]
      unfold londonAssignmentOrigin;rw [hi];simp
    rwa [Hx] at HH

#print axioms actual_london_global_shell_bound
#print axioms actual_london_assignment_shell_readout
#print axioms actual_london_rebased_assignment_geometry
end
end LondonLower
