import LondonActualNeutralDefectAbsorption

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J] {I:Type*} [Fintype I] [DecidableEq I]

def londonCoulombKernel (x y:E):ℝ:=(‖x-y‖)⁻¹

def londonSmearPair (ζ:E→ℝ)(x y:E)(r s:ℝ):ℝ:=
  ∫p:E×E,londonBlob ζ x r p.1*londonCoulombKernel p.1 p.2*londonBlob ζ y s p.2 ∂(μ.prod μ)

def londonSignedDensity (ζ:E→ℝ)(w:J→ℝ)(x:J→E)(r:J→ℝ)(S:Finset J)(u:E):ℝ:=
  ∑ j∈S,w j*londonBlob ζ (x j) (r j) u

def londonCoulombEnergy (ρ:E→ℝ):ℝ:=
  (1/2:ℝ)*(∫p:E×E,ρ p.1*londonCoulombKernel p.1 p.2*ρ p.2 ∂(μ.prod μ))

/-- Exact double physical integral of arbitrary signed finite
normalized blobs is the literal charged pair matrix, including self
terms. Actual pair integrability is the sole analytic premise. -/
theorem actual_london_signed_charge_energy
    (ζ:E→ℝ)(w:J→ℝ)(x:J→E)(r:J→ℝ)
    (hI:∀i j,Integrable (fun p:E×E=>londonBlob ζ (x i) (r i) p.1*londonCoulombKernel p.1 p.2*
      londonBlob ζ (x j) (r j) p.2) (μ.prod μ))(S:Finset J):
    londonCoulombEnergy μ (londonSignedDensity ζ w x r S)=
      (1/2:ℝ)*(∑i∈S,∑j∈S,w i*w j*londonSmearPair μ ζ (x i) (x j) (r i) (r j)) := by
  let F:=fun (i j:J)(p:E×E)=>londonBlob ζ (x i) (r i) p.1*londonCoulombKernel p.1 p.2*
    londonBlob ζ (x j) (r j) p.2
  have hE:(fun p:E×E=>londonSignedDensity ζ w x r S p.1*londonCoulombKernel p.1 p.2*
      londonSignedDensity ζ w x r S p.2)=
    fun p=>∑i∈S,∑j∈S,w i*w j*F i j p:=by
    funext p
    unfold londonSignedDensity
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  unfold londonCoulombEnergy
  rw [hE,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>(hI i j).const_mul _))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _=>(hI i j).const_mul _)]
  simp only [integral_const_mul,londonSmearPair,F]

/-- Literal physical decomposition into a finite partition of ionic
cells and exterior singletons. No extra artificial self-energy enters
cross groups. -/
theorem actual_london_cross_group_charge_energy
    (ζ:E→ℝ)(w:J→ℝ)(x:J→E)(r:J→ℝ)(cell:J→I)
    (hI:∀i j,Integrable (fun p:E×E=>londonBlob ζ (x i) (r i) p.1*londonCoulombKernel p.1 p.2*
      londonBlob ζ (x j) (r j) p.2) (μ.prod μ)):
    londonCoulombEnergy μ (londonSignedDensity ζ w x r Finset.univ)-
      (∑c:I,londonCoulombEnergy μ (londonSignedDensity ζ w x r (Finset.univ.filter (fun j=>cell j=c))))=
    (1/2:ℝ)*(∑i:J,∑j:J,if cell i≠cell j then w i*w j*londonSmearPair μ ζ (x i) (x j) (r i) (r j) else 0) := by
  let F:=fun i j:J=>w i*w j*londonSmearPair μ ζ (x i) (x j) (r i) (r j)
  simp_rw [actual_london_signed_charge_energy μ ζ w x r hI]
  rw [←Finset.mul_sum,←mul_sub]
  congr 1
  have H:(∑c:I,∑i∈Finset.univ.filter (fun j=>cell j=c),
      ∑j∈Finset.univ.filter (fun j=>cell j=c), F i j)=
      ∑i:J,∑j:J,if cell i=cell j then F i j else 0:=by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (cell i)]
    · simp
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:cell i=cell j
      · simp [h]
      · simp [h,Ne.symm h]
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  change (∑i:J,∑j:J,F i j)-(∑c:I,∑i∈Finset.univ.filter (fun j=>cell j=c),
    ∑j∈Finset.univ.filter (fun j=>cell j=c),F i j)=_
  rw [H,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:cell i=cell j <;> simp [h,F]

/-- Uniform true artificial self-energy bound from unit-pair Coulomb
bound at a common radius. Signs are handled before any lower-bound
comparison. -/
theorem actual_london_group_self_energy_bound
    (ζ:E→ℝ)(w:J→ℝ)(x:J→E)(r:J→ℝ)
    (hI:∀i j,Integrable (fun p:E×E=>londonBlob ζ (x i) (r i) p.1*londonCoulombKernel p.1 p.2*
      londonBlob ζ (x j) (r j) p.2) (μ.prod μ))(S:Finset J)
    {C R:ℝ}(hC:0≤C)(hR:0<R)(hW:∀j,|w j|≤1)
    (hPair:∀i∈S,∀j∈S,0≤londonSmearPair μ ζ (x i) (x j) (r i) (r j) ∧
      londonSmearPair μ ζ (x i) (x j) (r i) (r j)≤C/R):
    londonCoulombEnergy μ (londonSignedDensity ζ w x r S)≤
      C*((S.card:ℝ)^2)/R := by
  rw [actual_london_signed_charge_energy μ ζ w x r hI]
  have H:(∑i∈S,∑j∈S,w i*w j*londonSmearPair μ ζ (x i) (x j) (r i) (r j))≤
    ∑i∈S,∑j∈S,C/R:=by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hW':w i*w j≤1:=by
      have H:=mul_le_mul (hW i) (hW j) (abs_nonneg _) (by norm_num)
      rw [←abs_mul,one_mul] at H
      exact (le_abs_self (w i*w j)).trans H
    exact (mul_le_mul_of_nonneg_right hW' (hPair i hi j hj).1).trans
      (by simpa using (hPair i hi j hj).2)
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  have hP:0≤(S.card:ℝ)*((S.card:ℝ)*(C/R)):=by positivity
  calc
    _ ≤ (1/2:ℝ)*((S.card:ℝ)*((S.card:ℝ)*(C/R))):=mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ (S.card:ℝ)*((S.card:ℝ)*(C/R)):=by linarith only [hP]
    _ = _ := by ring

#print axioms actual_london_signed_charge_energy
#print axioms actual_london_cross_group_charge_energy
#print axioms actual_london_group_self_energy_bound
end
end LondonLower
