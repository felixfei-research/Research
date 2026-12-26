import RubinsteinDukePoissonHit

open Finset
open scoped BigOperators
namespace RubinsteinDuke
section Partial
variable {ι : Type*} [DecidableEq ι]

noncomputable def rdPartialWeight (ρ : ℝ) (R T : Finset ι) : ℝ :=
  ρ^T.card*(1-ρ)^(R\T).card

noncomputable def rdPartialExpectation (ρ : ℝ) (R : Finset ι) :
    (Finset ι → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∑ T ∈ R.powerset, rdPartialWeight ρ R T*F T
  map_add' F G := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a F := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl;intro T _;ring

theorem rdPartialExpectation_empty (ρ : ℝ) (F : Finset ι → ℝ) :
    rdPartialExpectation ρ ∅ F = F ∅ := by
  change (∑ T ∈ (∅ : Finset ι).powerset, rdPartialWeight ρ ∅ T*F T) = _
  simp [rdPartialWeight]

theorem rdPartialWeight_insert_absent (ρ : ℝ) (R T : Finset ι) (i : ι)
    (hR : i∉R) (hT : T⊆R) :
    rdPartialWeight ρ (insert i R) T = (1-ρ)*rdPartialWeight ρ R T := by
  have hiT : i∉T := fun h => hR (hT h)
  have he : insert i R \ T = insert i (R\T) := by ext j; by_cases h : j=i <;> simp [h,hiT]
  unfold rdPartialWeight
  rw [he,Finset.card_insert_of_notMem (fun h => hR (Finset.mem_sdiff.mp h).1),pow_succ]
  ring

theorem rdPartialWeight_insert_present (ρ : ℝ) (R T : Finset ι) (i : ι)
    (hR : i∉R) (hT : T⊆R) :
    rdPartialWeight ρ (insert i R) (insert i T) = ρ*rdPartialWeight ρ R T := by
  have hiT : i∉T := fun h => hR (hT h)
  unfold rdPartialWeight
  rw [Finset.card_insert_of_notMem hiT,Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem hR,pow_succ]
  ring

theorem rdPartialExpectation_insert (ρ : ℝ) (R : Finset ι) (i : ι) (hi : i∉R)
    (F : Finset ι → ℝ) :
    rdPartialExpectation ρ (insert i R) F =
      (1-ρ)*rdPartialExpectation ρ R F + ρ*rdPartialExpectation ρ R (fun T => F (insert i T)) := by
  change (∑ T ∈ (insert i R).powerset, rdPartialWeight ρ (insert i R) T*F T) =
    (1-ρ)*(∑ T ∈ R.powerset,rdPartialWeight ρ R T*F T) +
       ρ*(∑ T ∈ R.powerset,rdPartialWeight ρ R T*F (insert i T))
  rw [Finset.powerset_insert]
  have hdis : Disjoint R.powerset (R.powerset.image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro T hT hI
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hI
    exact hi (Finset.mem_powerset.mp hT (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hdis,Finset.sum_image]
  · rw [Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro T hT
      rw [rdPartialWeight_insert_absent ρ R T i hi (Finset.mem_powerset.mp hT)]
      ring
    · apply Finset.sum_congr rfl
      intro T hT
      rw [rdPartialWeight_insert_present ρ R T i hi (Finset.mem_powerset.mp hT)]
      ring
  · intro T hT U hU h
    have ht : i∉T := Finset.notMem_of_mem_powerset_of_notMem hT hi
    have hu : i∉U := Finset.notMem_of_mem_powerset_of_notMem hU hi
    have he := congrArg (fun A : Finset ι => A.erase i) h
    simpa [Finset.erase_insert ht,Finset.erase_insert hu] using he

theorem rdPartialExpectation_constant (ρ : ℝ) (R : Finset ι) (a : ℝ) :
    rdPartialExpectation ρ R (fun _ => a) = a := by
  induction R using Finset.induction_on with
  | empty => exact rdPartialExpectation_empty ρ _
  | insert i R hi ih => rw [rdPartialExpectation_insert ρ R i hi,ih]; ring

theorem rdPartialExpectation_mono (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (R : Finset ι)
    (F G : Finset ι → ℝ) (h : ∀ T⊆R, F T ≤ G T) :
    rdPartialExpectation ρ R F ≤ rdPartialExpectation ρ R G := by
  change (∑ T ∈ R.powerset,rdPartialWeight ρ R T*F T) ≤ ∑ T ∈ R.powerset,rdPartialWeight ρ R T*G T
  apply Finset.sum_le_sum
  intro T ht
  exact mul_le_mul_of_nonneg_left (h T (Finset.mem_powerset.mp ht))
    (by unfold rdPartialWeight; exact mul_nonneg (pow_nonneg hρ _) (pow_nonneg (sub_nonneg.mpr hρ') _))

theorem rdPartialExpectation_abs_insert_delta (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (R : Finset ι) (i : ι) (F : Finset ι → ℝ) (c : ℝ)
    (hF : ∀ T, |F (insert i T)-F T| ≤ c) :
    |rdPartialExpectation ρ R (fun T => F (insert i T))-rdPartialExpectation ρ R F| ≤ c := by
  rw [← map_sub]
  apply abs_le.mpr
  constructor
  · have hh := rdPartialExpectation_mono ρ hρ hρ' R (fun _ => -c)
      ((fun T => F (insert i T))-F) (fun T _ => (abs_le.mp (hF T)).1)
    rwa [rdPartialExpectation_constant] at hh
  · have hh := rdPartialExpectation_mono ρ hρ hρ' R ((fun T => F (insert i T))-F)
      (fun _ => c) (fun T _ => (abs_le.mp (hF T)).2)
    rwa [rdPartialExpectation_constant] at hh

end Partial

section Full
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rdPartialExpectation_univ (ρ : ℝ) (F : Finset ι → ℝ) :
    rdPartialExpectation ρ Finset.univ F = rdExpectation ρ F := by
  change (∑ T ∈ (Finset.univ : Finset ι).powerset,rdPartialWeight ρ Finset.univ T*F T) =
    ∑ T : Finset ι,rdProductWeight ρ T*F T
  have he : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by ext T;simp
  rw [he]
  simp [rdPartialWeight,rdProductWeight,Finset.prod_const]

end Full

/-- Bounded two-point exponential estimate from the actual elementary Taylor bound
| exp(x) - 1 - x | <= x² when |x|<=1. -/
theorem rd_two_point_mgf (ρ x y c t : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hc : 0 ≤ c) (ht : |t| * c ≤ 1) (hxy : |x-y| ≤ c) :
    (1-ρ)*Real.exp (t*(x-((1-ρ)*x+ρ*y))) +
      ρ*Real.exp (t*(y-((1-ρ)*x+ρ*y))) ≤ Real.exp (t^2*c^2) := by
  let m := (1-ρ)*x+ρ*y
  have hb0 : |x-m| ≤ c := by
    have he : x-m = ρ*(x-y) := by unfold m;ring
    rw [he,abs_mul,abs_of_nonneg hρ]
    exact (mul_le_mul_of_nonneg_left hxy hρ).trans (mul_le_of_le_one_left hc hρ')
  have hb1 : |y-m| ≤ c := by
    have he : y-m = (1-ρ)*(-(x-y)) := by unfold m;ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hρ')]
    exact (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hρ')).trans (mul_le_of_le_one_left hc (by linarith))
  have ht0 : |t*(x-m)| ≤ |t| * c := by rw [abs_mul];gcongr
  have ht1 : |t*(y-m)| ≤ |t| * c := by rw [abs_mul];gcongr
  have hs0 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ht0.trans ht))).2
  have hs1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ht1.trans ht))).2
  have hs0' : (t*(x-m))^2 ≤ t^2*c^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using hb0)) (sq_nonneg t)
  have hs1' : (t*(y-m))^2 ≤ t^2*c^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using hb1)) (sq_nonneg t)
  have h0 : Real.exp (t*(x-m)) ≤ 1+t*(x-m)+t^2*c^2 := by linarith
  have h1 : Real.exp (t*(y-m)) ≤ 1+t*(y-m)+t^2*c^2 := by linarith
  calc
    _ ≤ (1-ρ)*(1+t*(x-m)+t^2*c^2)+ρ*(1+t*(y-m)+t^2*c^2) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hρ')) (mul_le_mul_of_nonneg_left h1 hρ)
    _ = 1+t^2*c^2 := by unfold m;ring
    _ ≤ _ := by linarith [Real.add_one_le_exp (t^2*c^2)]

end RubinsteinDuke

#print axioms RubinsteinDuke.rdPartialExpectation_insert
#print axioms RubinsteinDuke.rdPartialExpectation_univ
#print axioms RubinsteinDuke.rd_two_point_mgf
