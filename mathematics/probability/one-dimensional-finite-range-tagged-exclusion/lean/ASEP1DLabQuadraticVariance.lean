import ASEP1DLabQuadraticPairCovariance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labPairCovCount (V:Finset ℤ) (x y:ℤ) (hx:x∈V) (hy:y∈V) (hxy:x≠y) (c:ℝ):
    (∑k∈V,∑l∈V.erase k,if (x=k∧y=l)∨(x=l∧y=k) then c else 0)=2*c:=by
  have h(k l:ℤ):(if (x=k∧y=l)∨(x=l∧y=k) then c else 0)=
      (if k=x then if l=y then c else 0 else 0)+(if k=y then if l=x then c else 0 else 0):=by
    by_cases h1:k=x<;>by_cases h2:k=y<;>by_cases h3:l=x<;>by_cases h4:l=y<;>
      simp_all [eq_comm]
  simp_rw [h,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel]
  simp [hx,hy,hxy,hxy.symm]
  ring

theorem labBlockQuadraticAverage_sq_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (hV:2≤V.card):
    (∫η,labBlockQuadraticAverage ρ V η ^ 2 ∂palmMeasure ρ hρ hρ1)=
      2*(ρ*(1-ρ))^2/((V.card:ℝ)*((V.card:ℝ)-1)):=by
  let μ:=palmMeasure ρ hρ hρ1
  let N:ℝ:=V.card
  have hN:2≤N:=by unfold N;exact_mod_cast hV
  have hN0:N≠0:=by linarith
  have hN1:N-1≠0:=by linarith
  let c:ℝ:=(ρ*(1-ρ))^2
  let f:=fun (x y:ℤ) (η:ℤ→Bool)=>labCenteredOcc ρ η x*labCenteredOcc ρ η y
  let E:=fun (x y k l:ℤ) (η:ℤ→Bool)=>f x y η*f k l η
  have hf(x y:ℤ):Measurable (f x y):=(labCenteredOcc_measurable ρ x).mul (labCenteredOcc_measurable ρ y)
  have hb(x y:ℤ)(η:ℤ→Bool):|f x y η|≤1:=by
    unfold f;rw [abs_mul]
    nlinarith [labCenteredOcc_bound ρ hρ hρ1 η x,labCenteredOcc_bound ρ hρ hρ1 η y,abs_nonneg (labCenteredOcc ρ η x),abs_nonneg (labCenteredOcc ρ η y)]
  have hI(x y k l:ℤ):Integrable (E x y k l) μ:=by
    apply Integrable.of_bound ((hf x y).mul (hf k l)).stronglyMeasurable.aestronglyMeasurable 1
    apply Eventually.of_forall;intro η
    change |f x y η*f k l η|≤1
    rw [abs_mul]
    nlinarith [hb x y η,hb k l η,abs_nonneg (f x y η),abs_nonneg (f k l η)]
  let Q:=fun η=>∑x∈V,∑y∈V.erase x,f x y η
  have he:(fun η=>Q η ^ 2)=(fun η=>∑x∈V,∑y∈V.erase x,∑k∈V,∑l∈V.erase k,E x y k l η):=by
    funext η
    unfold Q
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  have hE(x y:ℤ)(hx:x∈V)(hy:y∈V.erase x):
      (∫η,∑k∈V,∑l∈V.erase k,E x y k l η ∂μ)=2*c:=by
    have hy':y∈V∧x≠y:=⟨(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1.symm⟩
    rw [integral_finset_sum _ (fun k hk=>integrable_finset_sum _ (fun l hl=>hI x y k l))]
    have H(k:ℤ)(hk:k∈V):
      (∫η,∑l∈V.erase k,E x y k l η ∂μ)=∑l∈V.erase k,if (x=k∧y=l)∨(x=l∧y=k) then c else 0:=by
      rw [integral_finset_sum _ (fun l hl=>hI x y k l)]
      apply Finset.sum_congr rfl
      intro l hl
      exact labCenteredOcc_pairCovariance ρ hρ hρ1 x y k l hy'.2 (Finset.mem_erase.mp hl).1.symm
    rw [Finset.sum_congr rfl H]
    exact labPairCovCount V x y hx hy'.1 hy'.2 c
  have hQ:(∫η,Q η ^ 2 ∂μ)=N*(N-1)*(2*c):=by
    rw [he,integral_finset_sum V (fun x hx=>integrable_finset_sum _ (fun y hy=>integrable_finset_sum _ (fun k hk=>integrable_finset_sum _ (fun l hl=>hI x y k l))))]
    have H(x:ℤ)(hx:x∈V):
      (∫η,∑y∈V.erase x,∑k∈V,∑l∈V.erase k,E x y k l η ∂μ)=(N-1)*(2*c):=by
      rw [integral_finset_sum _ (fun y hy=>integrable_finset_sum _ (fun k hk=>integrable_finset_sum _ (fun l hl=>hI x y k l))),Finset.sum_congr rfl (fun y hy=>hE x y hx hy),Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hx,Nat.cast_sub (by omega)]
      simp [N]
    rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
    ring
  have hA:(fun η=>labBlockQuadraticAverage ρ V η ^ 2)=(fun η=>Q η ^ 2/(N*(N-1))^2):=by
    funext η
    unfold labBlockQuadraticAverage Q f N
    rw [div_pow]
  rw [hA,integral_div,hQ]
  change N*(N-1)*(2*c)/(N*(N-1))^2=2*c/(N*(N-1))
  field_simp
  <;> ring
#print axioms labPairCovCount
#print axioms labBlockQuadraticAverage_sq_mean
end
end ASEP1D
