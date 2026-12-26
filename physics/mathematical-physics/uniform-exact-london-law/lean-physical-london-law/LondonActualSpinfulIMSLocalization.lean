import LondonActualAssignmentRebase
import LondonActualNeutralAssignmentEquiv
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I J K:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J][Fintype K][DecidableEq K]

def londonAssignmentCutoff (χ:K→E→ℝ)(home:J→K)(q:J→E):ℝ:=∏i:J,χ (home i) (q i)

def londonSpinfulLocalized (χ:K→E→ℝ)(home:J→K)(Ψ:(J→E)→(J→Fin 2)→ℂ)
    (q:J→E)(σ:J→Fin 2):ℂ:=londonAssignmentCutoff χ home q • Ψ q σ

/-- Actual IMS multiplication preserves the compact smooth core,
not merely its proposed form identity. -/
theorem actual_london_localized_compact_core (χ:K→E→ℝ)(home:J→K)(Ψ:(J→E)→(J→Fin 2)→ℂ)
    (hχ:∀k,ContDiff ℝ 1 (χ k))(hΨ:∀σ,ContDiff ℝ 1 (fun x=>Ψ x σ))
    (hΨS:∀σ,HasCompactSupport (fun x=>Ψ x σ)):
    (∀σ,ContDiff ℝ 1 (fun q=>londonSpinfulLocalized χ home Ψ q σ))∧
    (∀σ,HasCompactSupport (fun q=>londonSpinfulLocalized χ home Ψ q σ)):=by
  have hP:ContDiff ℝ 1 (londonAssignmentCutoff χ home):=by
    unfold londonAssignmentCutoff
    exact contDiff_prod (fun i _=>(hχ (home i)).comp (ContinuousLinearMap.proj i : (J→E)→L[ℝ] E).contDiff)
  refine ⟨fun σ=>hP.smul (hΨ σ),?_⟩
  intro σ
  apply (hΨS σ).mono
  intro q hq h0
  exact hq (by simp [londonSpinfulLocalized,h0])

/-- Nonzero localized waves impose every actual single-particle
assignment support, simultaneously in all spin configurations. -/
theorem actual_london_localized_support (χ:K→E→ℝ)(home:J→K)(Ψ:(J→E)→(J→Fin 2)→ℂ)
    (q:J→E)(σ:J→Fin 2)(h:londonSpinfulLocalized χ home Ψ q σ≠0):
    ∀i:J,χ (home i) (q i)≠0:=by
  intro i hi;apply h
  have H:londonAssignmentCutoff χ home q=0:=Finset.prod_eq_zero (Finset.mem_univ i) hi
  simp [londonSpinfulLocalized,H]

/-- True localized spinful antisymmetry for any two electrons
within the same assignment color. -/
theorem actual_london_localized_samehome_swap (χ:K→E→ℝ)(home:J→K)(Ψ:(J→E)→(J→Fin 2)→ℂ)
    (hAnti:∀i j:J,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -Ψ q σ)
    (i j:J)(hij:i≠j)(hh:home i=home j)(q:J→E)(σ:J→Fin 2):
    londonSpinfulLocalized χ home Ψ (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))=
      -londonSpinfulLocalized χ home Ψ q σ:=by
  have hHome(k:J):home (Equiv.swap i j k)=home k:=by
    by_cases hi:k=i
    · subst k;simp [hh]
    · by_cases hj:k=j
      · subst k;simp [hh]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hCut:londonAssignmentCutoff χ home (fun k=>q (Equiv.swap i j k))=londonAssignmentCutoff χ home q:=by
    unfold londonAssignmentCutoff
    calc
      _=∏k:J,χ (home (Equiv.swap i j k)) (q (Equiv.swap i j k)):=by
        apply Finset.prod_congr rfl;intro k _;rw [hHome]
      _=_:=Equiv.prod_comp (Equiv.swap i j) (fun k=>χ (home k) (q k))
  rw [londonSpinfulLocalized,hCut,hAnti i j hij q σ,londonSpinfulLocalized,smul_neg]

/-- Rebased localized waves of equal-origin, equal-home electron
coordinates retain the physical same-color simultaneous spin swap. -/
theorem actual_london_rebased_localized_swap {A:Type*}[Fintype A][DecidableEq A]
    (e:A≃J)(a:J→E)(χ:K→E→ℝ)(home:J→K)(Ψ:(J→E)→(J→Fin 2)→ℂ)
    (hAnti:∀i j:J,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -Ψ q σ)
    (i j:A)(hij:i≠j)(hh:home (e i)=home (e j))(ha:a (e i)=a (e j))
    (q:A→E)(σ:A→Fin 2):
    londonRebasedWave e a (londonSpinfulLocalized χ home Ψ) (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))=
      -londonRebasedWave e a (londonSpinfulLocalized χ home Ψ) q σ:=by
  have hSwap(k:J):Equiv.swap i j (e.symm k)=e.symm (Equiv.swap (e i) (e j) k):=by
    by_cases hi:k=e i
    · subst k; simp
    · by_cases hj:k=e j
      · subst k;simp
      · have h1:e.symm k≠i:=by intro H;apply hi;rw [←H,e.apply_symm_apply]
        have h2:e.symm k≠j:=by intro H;apply hj;rw [←H,e.apply_symm_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hA(k:J):a (Equiv.swap (e i) (e j) k)=a k:=by
    by_cases hi:k=e i
    · subst k;simp [ha]
    · by_cases hj:k=e j
      · subst k;simp [ha]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hQ:londonAssignmentRebase e a (fun k=>q (Equiv.swap i j k))=
      fun k=>londonAssignmentRebase e a q (Equiv.swap (e i) (e j) k):=by
    funext k;simp_rw [london_assignment_rebase_apply];rw [hSwap,hA]
  have hS:londonRebasedSpin e (fun k=>σ (Equiv.swap i j k))=
      fun k=>londonRebasedSpin e σ (Equiv.swap (e i) (e j) k):=by
    funext k;simp_rw [london_rebased_spin_apply];rw [hSwap]
  unfold londonRebasedWave
  rw [hQ,hS]
  exact actual_london_localized_samehome_swap χ home Ψ hAnti (e i) (e j) (fun H=>hij (e.injective H)) hh _ _

#print axioms actual_london_localized_compact_core
#print axioms actual_london_localized_support
#print axioms actual_london_localized_samehome_swap
#print axioms actual_london_rebased_localized_swap
end
end LondonLower
