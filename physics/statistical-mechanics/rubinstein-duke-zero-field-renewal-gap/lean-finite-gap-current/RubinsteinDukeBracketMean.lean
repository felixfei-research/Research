import RubinsteinDukeCurrentIdentity

open Finset
open scoped BigOperators
namespace RubinsteinDuke
section Bernoulli
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def rdProductWeight (ρ : ℝ) (S : Finset ι) : ℝ :=
  (∏ _i ∈ S, ρ) * ∏ _i ∈ (Finset.univ : Finset ι) \ S, (1-ρ)

noncomputable def rdExpectation (ρ : ℝ) : (Finset ι → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∑ S : Finset ι, rdProductWeight ρ S * F S
  map_add' F G := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a F := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring

theorem rdExpectation_occupied_monomial (ρ : ℝ) (J : Finset ι) :
    rdExpectation ρ (fun S => ∏ i ∈ J, indicatorAt S i) = ρ^J.card := by
  classical
  have hprod :
      (∏ i : ι, (ρ + (if i ∈ J then (0:ℝ) else 1-ρ))) =
        ρ^J.card := by
    have h1 (i : ι) : ρ + (if i ∈ J then (0:ℝ) else 1-ρ) = if i∈J then ρ else 1 := by
      split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.prod_filter]
    have he : (Finset.univ : Finset ι).filter (· ∈ J) = J := by ext i; simp
    rw [he,Finset.prod_const]
  rw [← hprod,Finset.prod_add]
  have he : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by ext S; simp
  rw [he]
  change (∑ S : Finset ι, rdProductWeight ρ S * (∏ i ∈ J, indicatorAt S i)) = _
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : J ⊆ S
  · have hj : (∏ i ∈ J, indicatorAt S i) = 1 := Finset.prod_eq_one (fun i hi => by simp [indicatorAt,h hi])
    rw [hj,mul_one]
    unfold rdProductWeight
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ J := fun hh => (Finset.mem_sdiff.mp hi).2 (h hh)
    simp [hn]
  · obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp h
    have hj : (∏ i ∈ J, indicatorAt S i) = 0 := Finset.prod_eq_zero hi (by simp [indicatorAt,hni])
    have hcompl : i ∈ (Finset.univ : Finset ι) \ S := by simp [hni]
    have hz : (∏ j ∈ (Finset.univ : Finset ι) \ S, if j ∈ J then (0:ℝ) else 1-ρ) = 0 :=
      Finset.prod_eq_zero hcompl (by simp [hi])
    rw [hj,hz]
    ring

theorem rdExpectation_one (ρ : ℝ) : rdExpectation (ι:=ι) ρ (fun _ => 1) = 1 := by
  simpa using rdExpectation_occupied_monomial (ι:=ι) ρ ∅

theorem rdExpectation_indicator (ρ : ℝ) (i : ι) :
    rdExpectation ρ (fun S => indicatorAt S i) = ρ := by
  simpa using rdExpectation_occupied_monomial ρ ({i} : Finset ι)

theorem rdExpectation_indicator_pair (ρ : ℝ) (i j : ι) (h : i ≠ j) :
    rdExpectation ρ (fun S => indicatorAt S i * indicatorAt S j) = ρ^2 := by
  simpa [h,Finset.prod_insert] using rdExpectation_occupied_monomial ρ ({i,j} : Finset ι)

theorem rdExpectation_bulk_activity (ρ : ℝ) (i j : ι) (h : i ≠ j) :
    rdExpectation ρ (fun S => if activeEdge i j S then (1:ℝ) else 0) =
      2*ρ*(1-ρ) := by
  have hact (S : Finset ι) :
      (if activeEdge i j S then (1:ℝ) else 0) =
        indicatorAt S i + indicatorAt S j - 2*indicatorAt S i*indicatorAt S j := by
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> norm_num [activeEdge,indicatorAt,hi,hj]
  simp_rw [hact]
  have hlin : (fun S : Finset ι => indicatorAt S i + indicatorAt S j - 2*indicatorAt S i*indicatorAt S j) =
      (fun S : Finset ι => indicatorAt S i)+(fun S : Finset ι => indicatorAt S j) -
      (2:ℝ) • (fun S : Finset ι => indicatorAt S i * indicatorAt S j) := by
    funext S
    simp [mul_assoc]
  rw [hlin,map_sub,map_add,map_smul,rdExpectation_indicator,rdExpectation_indicator,
      rdExpectation_indicator_pair ρ i j h]
  simp
  ring

theorem rdExpectation_end_activity (d : ℝ) (hd : 0 ≤ d) (i : ι) :
    rdExpectation (occDensity d) (fun S => if i∈S then (1:ℝ) else 2*d) =
      2*(2*d+1)*occDensity d*(1-occDensity d) := by
  have hf : (fun S : Finset ι => if i∈S then (1:ℝ) else 2*d) =
      (fun S : Finset ι => indicatorAt S i) +
        (2*d) • ((fun _ : Finset ι => (1:ℝ)) - (fun S : Finset ι => indicatorAt S i)) := by
    funext S
    by_cases h : i∈S <;> simp [indicatorAt,h]
  rw [hf,map_add,map_smul,map_sub,rdExpectation_indicator,rdExpectation_one]
  simp only [smul_eq_mul]
  unfold occDensity
  have hk : 2*d+1 ≠ 0 := by positivity
  field_simp
  ring

end Bernoulli

noncomputable def rdBracketDensity (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) : ℝ :=
  let κ := 2*d+1
  let R := (n:ℝ)+2/κ
  ((if (0:Fin (n+1))∈S then 1 else 2*d)/κ^2 +
    (∑ i : Fin n, if activeEdge i.castSucc i.succ S then (1:ℝ) else 0) +
    (if Fin.last n∈S then 1 else 2*d)/κ^2) / R^2

/-- Exact expectation of the weighted jump-square rate in the finite product stationary law. -/
theorem rd_actual_bracket_mean (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    rdExpectation (occDensity d) (rdBracketDensity n d) =
      2*occDensity d*(1-occDensity d)/((n:ℝ)+2/(2*d+1)) := by
  let κ := 2*d+1
  let R := (n:ℝ)+2/κ
  let ρ := occDensity d
  have hk : 0 < κ := by unfold κ; positivity
  have hR : 0 < R := by unfold R; positivity
  let F₀ : Finset (Fin (n+1)) → ℝ := fun S => if (0:Fin (n+1))∈S then 1 else 2*d
  let F₁ : Finset (Fin (n+1)) → ℝ := fun S => if Fin.last n∈S then 1 else 2*d
  let G : Fin n → Finset (Fin (n+1)) → ℝ := fun i S => if activeEdge i.castSucc i.succ S then 1 else 0
  have hbr : rdBracketDensity n d = (1/R^2) • ((1/κ^2) • F₀ + (∑ i : Fin n,G i) + (1/κ^2) • F₁) := by
    funext S
    simp [rdBracketDensity,κ,R,F₀,F₁,G,Finset.sum_apply,div_eq_mul_inv]
    ring
  have he₀ : rdExpectation ρ F₀ = 2*κ*ρ*(1-ρ) := rdExpectation_end_activity d hd 0
  have he₁ : rdExpectation ρ F₁ = 2*κ*ρ*(1-ρ) := rdExpectation_end_activity d hd (Fin.last n)
  have heg (i : Fin n) : rdExpectation ρ (G i) = 2*ρ*(1-ρ) := by
    apply rdExpectation_bulk_activity
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  rw [hbr,map_smul,map_add,map_add,map_smul,map_smul,map_sum,he₀,he₁]
  have heg' (i : Fin n) : rdExpectation (occDensity d) (G i) = 2*ρ*(1-ρ) := heg i
  simp_rw [heg']
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul]
  change 1/R^2*(1/κ^2*(2*κ*ρ*(1-ρ))+(n:ℝ)*(2*ρ*(1-ρ))+1/κ^2*(2*κ*ρ*(1-ρ))) =
    2*ρ*(1-ρ)/R
  unfold R
  field_simp [hk.ne',hR.ne']
  ring

end RubinsteinDuke

#print axioms RubinsteinDuke.rdExpectation_occupied_monomial
#print axioms RubinsteinDuke.rdExpectation_bulk_activity
#print axioms RubinsteinDuke.rdExpectation_end_activity
#print axioms RubinsteinDuke.rd_actual_bracket_mean
