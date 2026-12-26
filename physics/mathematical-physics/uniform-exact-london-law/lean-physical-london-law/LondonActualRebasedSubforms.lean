import LondonActualAssignmentShellGeometry
import LondonActualRebasedEnergyForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A B I D:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B][Fintype I][DecidableEq I][Fintype D][DecidableEq D]

/-- True kinetic contribution of any finite selected electron index
family, and multiplication expectation in the full entangled wave. -/
def londonSpinKineticSub (b:I→E)(Ψ:(A→E)→(A→Fin 2)→ℂ)(f:D→A):ℝ:=
  (1/2:ℝ)*(∑σ:A→Fin 2,∑d:D,∑j:I,∫q:A→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (f d) (b j)‖^2 ∂londonManyMeasure μ A)

def londonSpinWeighted (Ψ:(A→E)→(A→Fin 2)→ℂ)(W:(A→E)→ℝ):ℝ:=
  ∑σ:A→Fin 2,∫q:A→E,W q*‖Ψ q σ‖^2 ∂londonManyMeasure μ A

def londonSpinWeightIntegrable (Ψ:(A→E)→(A→Fin 2)→ℂ)(W:(A→E)→ℝ):Prop:=
  ∀σ:A→Fin 2,Integrable (fun q:A→E=>W q*‖Ψ q σ‖^2) (londonManyMeasure μ A)

theorem actual_london_rebased_kinetic_sub (e:A≃B)(a:B→E)(b:I→E)(Ψ:(B→E)→(B→Fin 2)→ℂ)(f:D→A):
    londonSpinKineticSub μ b (londonRebasedWave e a Ψ) f=londonSpinKineticSub μ b Ψ (e ∘ f):=by
  unfold londonSpinKineticSub
  congr 1
  have hm:=actual_london_assignment_rebase_measure μ e a
  calc
    _=∑σ:A→Fin 2,∑d:D,∑j:I,∫q:B→E,‖londonComplexSiteSlope (fun x=>Ψ x (londonRebasedSpin e σ)) q (e (f d)) (b j)‖^2 ∂londonManyMeasure μ B:=by
      apply Finset.sum_congr rfl;intro σ _
      apply Finset.sum_congr rfl;intro d _
      apply Finset.sum_congr rfl;intro j _
      simp_rw [actual_london_rebased_slope]
      exact hm.integral_comp' (fun q=>‖londonComplexSiteSlope (fun x=>Ψ x (londonRebasedSpin e σ)) q (e (f d)) (b j)‖^2)
    _=_:=(londonRebasedSpin e).sum_comp (fun σ=>∑d:D,∑j:I,∫q:B→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (e (f d)) (b j)‖^2 ∂londonManyMeasure μ B)

lemma london_spin_weighted_rebase (e:A≃B)(a:B→E)(Ψ:(B→E)→(B→Fin 2)→ℂ)(W:(B→E)→ℝ):
    londonSpinWeighted μ (londonRebasedWave e a Ψ) (fun q=>W (londonAssignmentRebase e a q))=londonSpinWeighted μ Ψ W:=
  actual_london_rebased_weighted_integral μ e a Ψ W

lemma london_spin_weighted_add (Ψ:(A→E)→(A→Fin 2)→ℂ)(W V:(A→E)→ℝ)
    (hW:londonSpinWeightIntegrable μ Ψ W)(hV:londonSpinWeightIntegrable μ Ψ V):
    londonSpinWeighted μ Ψ (fun q=>W q+V q)=londonSpinWeighted μ Ψ W+londonSpinWeighted μ Ψ V:=by
  unfold londonSpinWeighted
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [add_mul]
  exact integral_add (hW σ) (hV σ)
lemma london_spin_weighted_sub (Ψ:(A→E)→(A→Fin 2)→ℂ)(W V:(A→E)→ℝ)
    (hW:londonSpinWeightIntegrable μ Ψ W)(hV:londonSpinWeightIntegrable μ Ψ V):
    londonSpinWeighted μ Ψ (fun q=>W q-V q)=londonSpinWeighted μ Ψ W-londonSpinWeighted μ Ψ V:=by
  unfold londonSpinWeighted
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [sub_mul];exact integral_sub (hW σ) (hV σ)
lemma london_spin_weighted_const_mul (Ψ:(A→E)→(A→Fin 2)→ℂ)(W:(A→E)→ℝ)(c:ℝ):
    londonSpinWeighted μ Ψ (fun q=>c*W q)=c*londonSpinWeighted μ Ψ W:=by
  unfold londonSpinWeighted;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [mul_assoc,integral_const_mul]
lemma london_spin_weighted_const (Ψ:(A→E)→(A→Fin 2)→ℂ)(c:ℝ):
    londonSpinWeighted μ Ψ (fun _=>c)=c*londonSpinfulMass μ Ψ:=by
  unfold londonSpinWeighted londonSpinfulMass
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro σ _;exact integral_const_mul c _
lemma london_spin_weighted_finset_sum {K:Type*}(T:Finset K)(Ψ:(A→E)→(A→Fin 2)→ℂ)(W:K→(A→E)→ℝ)
    (hW:∀k∈T,londonSpinWeightIntegrable μ Ψ (W k)):
    londonSpinWeighted μ Ψ (fun q=>∑k∈T,W k q)=∑k∈T,londonSpinWeighted μ Ψ (W k):=by
  unfold londonSpinWeighted
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [Finset.sum_mul]
  exact integral_finset_sum T (fun k hk=>hW k hk σ)
lemma london_spin_weighted_add_integrable (Ψ:(A→E)→(A→Fin 2)→ℂ)(W V:(A→E)→ℝ)
    (hW:londonSpinWeightIntegrable μ Ψ W)(hV:londonSpinWeightIntegrable μ Ψ V):
    londonSpinWeightIntegrable μ Ψ (fun q=>W q+V q):=by intro σ;simp_rw [add_mul];exact (hW σ).add (hV σ)
lemma london_spin_weighted_sub_integrable (Ψ:(A→E)→(A→Fin 2)→ℂ)(W V:(A→E)→ℝ)
    (hW:londonSpinWeightIntegrable μ Ψ W)(hV:londonSpinWeightIntegrable μ Ψ V):
    londonSpinWeightIntegrable μ Ψ (fun q=>W q-V q):=by intro σ;simp_rw [sub_mul];exact (hW σ).sub (hV σ)
lemma london_spin_weighted_sum_integrable {K:Type*}(T:Finset K)(Ψ:(A→E)→(A→Fin 2)→ℂ)(W:K→(A→E)→ℝ)
    (hW:∀k∈T,londonSpinWeightIntegrable μ Ψ (W k)):
    londonSpinWeightIntegrable μ Ψ (fun q=>∑k∈T,W k q):=by intro σ;simp_rw [Finset.sum_mul];exact integrable_finset_sum T (fun k hk=>hW k hk σ)
lemma london_spin_weighted_const_mul_integrable (Ψ:(A→E)→(A→Fin 2)→ℂ)(W:(A→E)→ℝ)(c:ℝ)
    (hW:londonSpinWeightIntegrable μ Ψ W):londonSpinWeightIntegrable μ Ψ (fun q=>c*W q):=by intro σ;simp_rw [mul_assoc];exact (hW σ).const_mul c
lemma london_spin_weighted_congr (Ψ:(A→E)→(A→Fin 2)→ℂ)(W V:(A→E)→ℝ)
    (hEq:∀q σ,Ψ q σ≠0→W q=V q):londonSpinWeighted μ Ψ W=londonSpinWeighted μ Ψ V:=by
  unfold londonSpinWeighted;apply Finset.sum_congr rfl;intro σ _
  apply integral_congr_ae;filter_upwards [] with q
  by_cases h:Ψ q σ=0
  · simp [h]
  · rw [hEq q σ h]

/-- Full compact-core energy is the sum of the genuine kinetic integral
and multiplication expectation, with both integrability proofs explicit. -/
theorem actual_london_literal_energy_components (b:I→E)(Ψ:(A→E)→(A→Fin 2)→ℂ)(W:(A→E)→ℝ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (hW:londonSpinWeightIntegrable μ Ψ W):
    londonSpinfulLiteralEnergy μ b W Ψ=londonSpinKineticSub μ b Ψ (id:A→A)+londonSpinWeighted μ Ψ W:=by
  unfold londonSpinfulLiteralEnergy londonSpinKineticSub londonSpinWeighted londonLiteralComplexEnergyDensity
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro σ _
  have H(i:A)(j:I):Integrable (fun q:A→E=>‖londonComplexSiteSlope (fun x=>Ψ x σ) q i (b j)‖^2) (londonManyMeasure μ A):=
    actual_london_complex_kinetic_integrable μ _ (hΨ σ) (hΨS σ) i (b j)
  rw [integral_add ((integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>H i j))).const_mul (1/2:ℝ)) (hW σ),integral_const_mul]
  rw [integral_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>H i j))]
  simp_rw [integral_finset_sum Finset.univ (fun j _=>H _ j)];rfl

#print axioms actual_london_rebased_kinetic_sub
#print axioms london_spin_weighted_add
#print axioms london_spin_weighted_finset_sum
#print axioms actual_london_literal_energy_components
end
end LondonLower
