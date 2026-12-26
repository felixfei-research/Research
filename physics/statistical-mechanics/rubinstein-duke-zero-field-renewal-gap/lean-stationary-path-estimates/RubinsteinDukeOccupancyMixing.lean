import RubinsteinDukeDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdOccIter (n : ℕ) (d : ℝ) (k : ℕ) (F : Finset (Fin (n+1)) → ℝ) :
    Finset (Fin (n+1)) → ℝ :=
  match k with
  | 0 => F
  | k+1 => rdAttemptKernel n d (rdOccIter n d k F)

theorem rdOccIter_stationary (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (F : Finset (Fin (n+1)) → ℝ) :
    rdExpectation (occDensity d) (rdOccIter n d k F) = rdExpectation (occDensity d) F := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rdOccIter,rdAttemptKernel_preserves_stationary n d hd,ih]

theorem rdBarrier_nonnegative (n : ℕ) (D : Finset (Fin (n+1))) : 0 ≤ subsetBarrier n D :=
  Finset.sum_nonneg (fun r _ => (siteBarrier_pos n r).le)

theorem rdBarrier_nonempty_ge_one (n : ℕ) (D : Finset (Fin (n+1))) (hD : D.Nonempty) :
    1 ≤ subsetBarrier n D := by
  obtain ⟨r,hr⟩ := hD
  have h : siteBarrier n r ≤ subsetBarrier n D :=
    Finset.single_le_sum (fun j _ => (siteBarrier_pos n j).le) hr
  refine (show 1 ≤ siteBarrier n r by
    unfold siteBarrier
    have hp : (r.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show r.val ≤ n by omega)
    have hprod : 0 ≤ (r.val:ℝ)*((n:ℝ)-(r.val:ℝ)) := mul_nonneg (by positivity) (sub_nonneg.mpr hp)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]).trans h

theorem rdBarrier_uniform_upper (n : ℕ) (D : Finset (Fin (n+1))) :
    subsetBarrier n D ≤ ((n:ℝ)+1)*((n:ℝ)+2)^2 := by
  unfold subsetBarrier
  refine (Finset.sum_le_sum (fun r _ => siteBarrier_upper n r)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : D.card ≤ n+1 := by
    have h := Finset.card_le_univ D
    simpa using h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- Actual common-clock coupling controls the difference of every bounded test
through the sum of the two direction discrepancy expectations. -/
theorem rdOccIter_common_clock_test_bound (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ D,0≤F D ∧ F D≤1)
    (S T : Finset (Fin (n+1))) :
    |rdOccIter n d k F S-rdOccIter n d k F T| ≤
      rdDiscrepancyIter n d k (subsetBarrier n) (T\S) +
      rdDiscrepancyIter n d k (subsetBarrier n) (S\T) := by
  induction k generalizing S T with
  | zero =>
    change |F S-F T| ≤ subsetBarrier n (T\S)+subsetBarrier n (S\T)
    by_cases he : S=T
    · subst T; simp [subsetBarrier]
    · have hh : |F S-F T| ≤ 1 := abs_le.mpr ⟨by linarith [(hF S).1,(hF T).2],by linarith [(hF S).2,(hF T).1]⟩
      by_cases hsub : S⊆T
      · have hn : (T\S).Nonempty := by
          by_contra! h
          have ht : T⊆S := by
            intro r hr
            by_contra hi
            have hh : r ∈ T\S := Finset.mem_sdiff.mpr ⟨hr,hi⟩
            rw [Finset.not_nonempty_iff_eq_empty.mp h] at hh
            exact Finset.notMem_empty _ hh
          exact he (Finset.Subset.antisymm hsub ht)
        exact hh.trans ((rdBarrier_nonempty_ge_one n _ hn).trans (le_add_of_nonneg_right (rdBarrier_nonnegative n _)))
      · obtain ⟨r,hr,ht⟩ := Finset.not_subset.mp hsub
        exact hh.trans ((rdBarrier_nonempty_ge_one n _ ⟨r,Finset.mem_sdiff.mpr ⟨hr,ht⟩⟩).trans
          (le_add_of_nonneg_left (rdBarrier_nonnegative n _)))
  | succ k ih =>
    simp only [rdOccIter,rdDiscrepancyIter]
    change |(∑ a : RDAttempt n,rdAttemptProbability d a*rdOccIter n d k F (rdAttemptNext S a))-
      (∑ a : RDAttempt n,rdAttemptProbability d a*rdOccIter n d k F (rdAttemptNext T a))| ≤
      (∑ a : RDAttempt n,rdAttemptProbability d a*rdDiscrepancyIter n d k (subsetBarrier n) (rdDiscrepancyNext (T\S) a))+
      (∑ a : RDAttempt n,rdAttemptProbability d a*rdDiscrepancyIter n d k (subsetBarrier n) (rdDiscrepancyNext (S\T) a))
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    simp_rw [← mul_sub,← mul_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro a _
    rw [abs_mul,abs_of_nonneg (rdAttemptProbability_nonnegative d hd a),
      ← rdActual_common_clock_discrepancy S T a,← rdActual_common_clock_discrepancy T S a]
    exact mul_le_mul_of_nonneg_left (ih (rdAttemptNext S a) (rdAttemptNext T a))
      (rdAttemptProbability_nonnegative d hd a)

theorem rdOccIter_uniform_test_difference (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ D,0≤F D ∧ F D≤1)
    (S T : Finset (Fin (n+1))) :
    |rdOccIter n d k F S-rdOccIter n d k F T| ≤
      (2*((n:ℝ)+1)*((n:ℝ)+2)^2)*(rdDiscrepancyContraction n d)^k := by
  let c := rdDiscrepancyContraction n d
  have hc := (rdDiscrepancyContraction_bounds n d hd).1
  calc
    _ ≤ _ := rdOccIter_common_clock_test_bound n d hd k F hF S T
    _ ≤ c^k*subsetBarrier n (T\S)+c^k*subsetBarrier n (S\T) := add_le_add
      (rdDiscrepancyIter_barrier_decay n d hd k _) (rdDiscrepancyIter_barrier_decay n d hd k _)
    _ ≤ c^k*(((n:ℝ)+1)*((n:ℝ)+2)^2)+c^k*(((n:ℝ)+1)*((n:ℝ)+2)^2) := add_le_add
      (mul_le_mul_of_nonneg_left (rdBarrier_uniform_upper n _) (pow_nonneg hc k))
      (mul_le_mul_of_nonneg_left (rdBarrier_uniform_upper n _) (pow_nonneg hc k))
    _ = _ := by unfold c;ring

/-- Test-function total-variation bound against the actual normalized stationary law,
uniformly over initial occupations, through k actual attempts. -/
theorem rdOccIter_uniform_stationary_test_bound (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ D,0≤F D ∧ F D≤1) (S : Finset (Fin (n+1))) :
    |rdOccIter n d k F S-rdExpectation (occDensity d) F| ≤
      (2*((n:ℝ)+1)*((n:ℝ)+2)^2)*(rdDiscrepancyContraction n d)^k := by
  let ρ := occDensity d
  let C := (2*((n:ℝ)+1)*((n:ℝ)+2)^2)*(rdDiscrepancyContraction n d)^k
  have hρ := rdOccDensity_interval d hd
  have hpoint (D : Finset (Fin (n+1))) := abs_le.mp (rdOccIter_uniform_test_difference n d hd k F hF S D)
  have hmean : rdExpectation ρ (fun T => rdOccIter n d k F S-rdOccIter n d k F T) =
      rdOccIter n d k F S-rdExpectation ρ F := by
    have he : (fun T => rdOccIter n d k F S-rdOccIter n d k F T) =
        ((rdOccIter n d k F S) • (fun _ => (1:ℝ)))-rdOccIter n d k F := by
      funext T; simp
    rw [he,map_sub,map_smul,rdExpectation_one,rdOccIter_stationary n d hd]
    simp [ρ]
  rw [← hmean]
  apply abs_le.mpr
  constructor
  · have hh := rdExpectation_mono ρ hρ.1 hρ.2 (fun _ => -C)
      (fun T => rdOccIter n d k F S-rdOccIter n d k F T) (fun T => (hpoint T).1)
    have he : rdExpectation (ι:=Fin (n+1)) ρ (fun _ => -C) = -C := by
      rw [show (fun _ : Finset (Fin (n+1)) => -C) = (-C) • (fun _ => (1:ℝ)) by funext T;simp,
        map_smul,rdExpectation_one];simp
    rwa [he] at hh
  · have hh := rdExpectation_mono ρ hρ.1 hρ.2
      (fun T => rdOccIter n d k F S-rdOccIter n d k F T) (fun _ => C) (fun T => (hpoint T).2)
    have he : rdExpectation (ι:=Fin (n+1)) ρ (fun _ => C) = C := by
      rw [show (fun _ : Finset (Fin (n+1)) => C) = C • (fun _ => (1:ℝ)) by funext T;simp,
        map_smul,rdExpectation_one];simp
    rwa [he] at hh

theorem rdPoissonNormalizer_eq_exp (lam : ℝ) : rdPoissonNormalizer lam = Real.exp lam := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rfl

theorem rdPoisson_geometric (lam q : ℝ) (_hlam : 0 ≤ lam) :
    ∑' k : ℕ, rdPoissonMass lam k * q^k = Real.exp (lam*(q-1)) := by
  have he (k : ℕ) : rdPoissonMass lam k * q^k = rdPoissonTerm (lam*q) k / rdPoissonNormalizer lam := by
    unfold rdPoissonMass rdPoissonTerm
    rw [mul_pow]
    ring
  simp_rw [he]
  rw [tsum_div_const]
  change rdPoissonNormalizer (lam*q) / rdPoissonNormalizer lam = _
  rw [rdPoissonNormalizer_eq_exp,rdPoissonNormalizer_eq_exp,← Real.exp_sub]
  congr 1
  ring

noncomputable def rdPoissonOccExpectation (n : ℕ) (d lam : ℝ)
    (F : Finset (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) : ℝ :=
  ∑' k : ℕ,rdPoissonMass lam k*rdOccIter n d k F S

theorem rdOccIter_test_interval (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ D,0≤F D ∧ F D≤1) (S : Finset (Fin (n+1))) :
    0≤rdOccIter n d k F S ∧ rdOccIter n d k F S≤1 := by
  induction k generalizing S with
  | zero => exact hF S
  | succ k ih =>
    rw [rdOccIter]
    exact ⟨rdAttemptKernel_nonnegative n d hd _ (fun D => (ih D).1) S,
      (rdAttemptKernel_mono n d hd _ (fun _ => 1) (fun D => (ih D).2) S).trans (rdAttemptKernel_one n d hd S).le⟩

/-- Uniform total-variation bounded-test error after an independent Poisson count of
actual attempts, with parameter Λt. This gives the required order L² log L mixing
time (polynomial prefactor, exponential diffusive-rate decay). -/
theorem rdActual_occupancy_poisson_test_mixing (n : ℕ) (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ D,0≤F D ∧ F D≤1) (S : Finset (Fin (n+1))) :
    |rdPoissonOccExpectation n d (rdAttemptTotalRate n d*t) F S-rdExpectation (occDensity d) F| ≤
      (2*((n:ℝ)+1)*((n:ℝ)+2)^2)*Real.exp (-(2/((n:ℝ)+2)^2)*t) := by
  let Λ := rdAttemptTotalRate n d
  let lam := Λ*t
  let m := rdExpectation (occDensity d) F
  let q := rdDiscrepancyContraction n d
  let C := 2*((n:ℝ)+1)*((n:ℝ)+2)^2
  have hΛ : 0 < Λ := rdAttemptTotalRate_pos n d hd
  have hlam : 0 ≤ lam := mul_nonneg hΛ.le ht
  have hq := rdDiscrepancyContraction_bounds n d hd
  have hs : Summable (fun k : ℕ => rdPoissonMass lam k*rdOccIter n d k F S) :=
    (rdPoissonMass_summable lam).of_nonneg_of_le
      (fun k => mul_nonneg (rdPoissonMass_nonnegative lam hlam k) (rdOccIter_test_interval n d hd k F hF S).1)
      (fun k => mul_le_of_le_one_right (rdPoissonMass_nonnegative lam hlam k) (rdOccIter_test_interval n d hd k F hF S).2)
  have hsm : Summable (fun k : ℕ => rdPoissonMass lam k*m) := (rdPoissonMass_summable lam).mul_right m
  have hsq : Summable (fun k : ℕ => rdPoissonMass lam k*q^k) :=
    (rdPoissonMass_summable lam).of_nonneg_of_le
      (fun k => mul_nonneg (rdPoissonMass_nonnegative lam hlam k) (pow_nonneg hq.1 k))
      (fun k => mul_le_of_le_one_right (rdPoissonMass_nonnegative lam hlam k) (pow_le_one₀ hq.1 hq.2))
  have hsc : Summable (fun k : ℕ => rdPoissonMass lam k*(C*q^k)) := by
    convert hsq.mul_left C using 1
    funext k;ring
  have hdiff : Summable (fun k : ℕ => rdPoissonMass lam k*(rdOccIter n d k F S-m)) := by
    convert hs.sub hsm using 1
    funext k;ring
  have hbound (k : ℕ) :
    |rdPoissonMass lam k*(rdOccIter n d k F S-m)| ≤ rdPoissonMass lam k*(C*q^k) := by
    rw [abs_mul,abs_of_nonneg (rdPoissonMass_nonnegative lam hlam k)]
    exact mul_le_mul_of_nonneg_left (rdOccIter_uniform_stationary_test_bound n d hd k F hF S)
      (rdPoissonMass_nonnegative lam hlam k)
  have habs : Summable (fun k : ℕ => |rdPoissonMass lam k*(rdOccIter n d k F S-m)|) :=
    hsc.of_nonneg_of_le (fun _ => abs_nonneg _) hbound
  have hn : Summable (fun k : ℕ => ‖rdPoissonMass lam k*(rdOccIter n d k F S-m)‖) := by
    simpa only [Real.norm_eq_abs] using habs
  have hn' := norm_tsum_le_tsum_norm hn
  simp only [Real.norm_eq_abs] at hn'
  have hsum := hn'.trans (habs.tsum_le_tsum hbound hsc)
  have hleft : (∑' k : ℕ,rdPoissonMass lam k*(rdOccIter n d k F S-m)) =
      rdPoissonOccExpectation n d lam F S-m := by
    simp_rw [mul_sub]
    rw [hs.tsum_sub hsm,tsum_mul_right,rdPoissonMass_total lam hlam,one_mul]
    rfl
  have hright : (∑' k : ℕ,rdPoissonMass lam k*(C*q^k)) =
      C*Real.exp (-(2/((n:ℝ)+2)^2)*t) := by
    simp_rw [mul_left_comm (rdPoissonMass lam _) C]
    rw [tsum_mul_left,rdPoisson_geometric lam q hlam]
    congr 2
    unfold lam q rdDiscrepancyContraction Λ
    field_simp [(rdAttemptTotalRate_pos n d hd).ne']
    ring
  rw [hleft,hright] at hsum
  exact hsum

/-- An explicit diffusive logarithmic burn-in, with error tending to zero for
all initial configurations and all [0,1]-valued tests. -/
noncomputable def rdOccupancyBurnIn (n : ℕ) : ℝ :=
  2*((n:ℝ)+2)^2*Real.log ((n:ℝ)+2)

theorem rdActual_occupancy_burn_in (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ D,0≤F D ∧ F D≤1) (S : Finset (Fin (n+1))) :
    |rdPoissonOccExpectation n d (rdAttemptTotalRate n d*rdOccupancyBurnIn n) F S-
      rdExpectation (occDensity d) F| ≤ 2/((n:ℝ)+2) := by
  let L := (n:ℝ)+2
  have hL : 0 < L := by unfold L; positivity
  have hL1 : 1 ≤ L := by unfold L; linarith [show 0 ≤ (n:ℝ) by positivity]
  have ht : 0 ≤ rdOccupancyBurnIn n := by
    change 0 ≤ 2*L^2*Real.log L
    exact mul_nonneg (by positivity) (Real.log_nonneg hL1)
  refine (rdActual_occupancy_poisson_test_mixing n d _ hd ht F hF S).trans ?_
  change (2*((n:ℝ)+1)*L^2)*Real.exp (-(2/L^2)*(2*L^2*Real.log L)) ≤ 2/L
  rw [show -(2/L^2)*(2*L^2*Real.log L) = -(4*Real.log L) by field_simp;ring,
      Real.exp_neg,show (4:ℝ)*Real.log L = ((4:ℕ):ℝ)*Real.log L by norm_num,
      Real.exp_nat_mul,Real.exp_log hL]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos hL _) hL).mpr
  have hN : (n:ℝ)+1 ≤ L := by unfold L;linarith
  have h := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 2*L^3)
  nlinarith only [h]

end RubinsteinDuke

#print axioms RubinsteinDuke.rdOccIter_common_clock_test_bound
#print axioms RubinsteinDuke.rdOccIter_uniform_stationary_test_bound
#print axioms RubinsteinDuke.rdPoissonNormalizer_eq_exp
#print axioms RubinsteinDuke.rdPoisson_geometric
#print axioms RubinsteinDuke.rdActual_occupancy_poisson_test_mixing
#print axioms RubinsteinDuke.rdActual_occupancy_burn_in
