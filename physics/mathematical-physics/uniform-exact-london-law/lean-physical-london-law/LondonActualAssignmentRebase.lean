import LondonActualUniformSpinfulNeutralDefectC6
import LondonActualGroupPartitionMeasure
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

/-- Actual affine assignment map: regroup electron labels and translate
positions to the chosen local nuclear origins, without changing measure. -/
def londonAssignmentRebase (e:A≃B)(a:B→E):(A→E)≃ᵐ(B→E):=
  (MeasurableEquiv.piCongrLeft (fun _:B=>E) e).trans (MeasurableEquiv.addLeft a)

lemma london_assignment_rebase_apply (e:A≃B)(a:B→E)(q:A→E)(i:B):
    londonAssignmentRebase e a q i=a i+q (e.symm i):=by
  change a i+((Equiv.piCongrLeft (fun _:B=>E) e) q i)=_
  rw [Equiv.piCongrLeft_apply]
  simp

theorem actual_london_assignment_rebase_measure (e:A≃B)(a:B→E):
    MeasurePreserving (londonAssignmentRebase e a) (londonManyMeasure μ A) (londonManyMeasure μ B):=by
  exact (measurePreserving_add_left (londonManyMeasure μ B) a).comp
     (measurePreserving_piCongrLeft (fun _:B=>μ) e)

def londonRebasedSpin (e:A≃B):(A→Fin 2)≃(B→Fin 2):=
  Equiv.piCongrLeft (fun _:B=>Fin 2) e

lemma london_rebased_spin_apply (e:A≃B)(σ:A→Fin 2)(i:B):
    londonRebasedSpin e σ i=σ (e.symm i):=by
  unfold londonRebasedSpin;rw [Equiv.piCongrLeft_apply];simp

def londonRebasedWave (e:A≃B)(a:B→E)(Ψ:(B→E)→(B→Fin 2)→ℂ)
    (q:A→E)(σ:A→Fin 2):ℂ:=Ψ (londonAssignmentRebase e a q) (londonRebasedSpin e σ)

/-- All-spin physical mass and arbitrary multiplication integrals are
invariant under the actual affine regrouping, without product-state assumptions. -/
theorem actual_london_rebased_weighted_integral (e:A≃B)(a:B→E)(Ψ:(B→E)→(B→Fin 2)→ℂ)
    (W:(B→E)→ℝ):
    (∑σ:A→Fin 2,∫q:A→E,W (londonAssignmentRebase e a q)*‖londonRebasedWave e a Ψ q σ‖^2 ∂londonManyMeasure μ A)=
      ∑s:B→Fin 2,∫x:B→E,W x*‖Ψ x s‖^2 ∂londonManyMeasure μ B:=by
  have hm:=actual_london_assignment_rebase_measure μ e a
  unfold londonRebasedWave
  calc
    _=∑σ:A→Fin 2,∫x:B→E,W x*‖Ψ x (londonRebasedSpin e σ)‖^2 ∂londonManyMeasure μ B:=by
      apply Finset.sum_congr rfl;intro σ _;exact hm.integral_comp' (fun x=>W x*‖Ψ x (londonRebasedSpin e σ)‖^2)
    _=_:=(londonRebasedSpin e).sum_comp (fun s=>∫x:B→E,W x*‖Ψ x s‖^2 ∂londonManyMeasure μ B)

/-- Physical C¹ compact core is invariant under an actual affine permutation. -/
theorem actual_london_rebased_compact_core (e:A≃B)(a:B→E)(Ψ:(B→E)→(B→Fin 2)→ℂ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun x=>Ψ x σ))(hΨS:∀σ,HasCompactSupport (fun x=>Ψ x σ)):
    (∀σ,ContDiff ℝ 1 (fun q=>londonRebasedWave e a Ψ q σ))∧
    (∀σ,HasCompactSupport (fun q=>londonRebasedWave e a Ψ q σ)):=by
  let l:=ContinuousLinearEquiv.piCongrLeft ℝ (fun _:B=>E) e
  have hL(q:A→E):l q=(fun i:B=>q (e.symm i)):=by
    funext i;change (Equiv.piCongrLeft (fun _:B=>E) e) q i=_;rw [Equiv.piCongrLeft_apply];simp
  have hEq:(fun q:A→E=>londonAssignmentRebase e a q)=(fun q:A→E=>a+l q):=by
    funext q i;rw [london_assignment_rebase_apply,hL];rfl
  refine ⟨?_,?_⟩
  · intro σ
    have H:ContDiff ℝ 1 (fun q:A→E=>a+l q):=contDiff_const.add l.contDiff
    change ContDiff ℝ 1 ((fun x=>Ψ x (londonRebasedSpin e σ)) ∘ (fun q:A→E=>londonAssignmentRebase e a q))
    rw [hEq]
    exact (hΨ (londonRebasedSpin e σ)).comp H
  · intro σ
    let h:=l.toHomeomorph.trans (Homeomorph.addLeft a)
    have H:(fun q:A→E=>h q)=(fun q:A→E=>londonAssignmentRebase e a q):=by
      funext q i;rw [london_assignment_rebase_apply];change a i+l q i=_;rw [hL]
    have hs:HasCompactSupport ((fun x:B→E=>Ψ x (londonRebasedSpin e σ)) ∘ h):=(hΨS _).comp_homeomorph h
    change HasCompactSupport (fun q:A→E=>Ψ (londonAssignmentRebase e a q) (londonRebasedSpin e σ))
    change HasCompactSupport ((fun x:B→E=>Ψ x (londonRebasedSpin e σ)) ∘ (fun q:A→E=>londonAssignmentRebase e a q))
    rw [←H]
    exact hs

/-- Coordinate derivatives are transferred by the literal affine line,
so the full kinetic energy is not altered by regrouping. -/
lemma london_assignment_rebase_line (e:A≃B)(a:B→E)(q:A→E)(i:A)(v:E)(t:ℝ):
    londonAssignmentRebase e a (londonSiteLine q i v t)=
      londonSiteLine (londonAssignmentRebase e a q) (e i) v t:=by
  funext k
  simp_rw [london_assignment_rebase_apply]
  by_cases hk:k=e i
  · subst k
    simp [londonSiteLine,london_assignment_rebase_apply,add_assoc]
    rw [e.symm_apply_apply,Function.update_self]
  · have hn:e.symm k≠i:=by intro H;apply hk;rw [←H,e.apply_symm_apply]
    simp [londonSiteLine,Function.update_of_ne hk,Function.update_of_ne hn,london_assignment_rebase_apply]

theorem actual_london_rebased_slope (e:A≃B)(a:B→E)(Ψ:(B→E)→(B→Fin 2)→ℂ)
    (q:A→E)(σ:A→Fin 2)(i:A)(v:E):
    londonComplexSiteSlope (fun x=>londonRebasedWave e a Ψ x σ) q i v=
      londonComplexSiteSlope (fun x=>Ψ x (londonRebasedSpin e σ)) (londonAssignmentRebase e a q) (e i) v:=by
  unfold londonComplexSiteSlope londonRebasedWave
  simp_rw [london_assignment_rebase_line]

#print axioms actual_london_assignment_rebase_measure
#print axioms actual_london_rebased_weighted_integral
#print axioms actual_london_rebased_compact_core
#print axioms actual_london_rebased_slope
end
end LondonLower
