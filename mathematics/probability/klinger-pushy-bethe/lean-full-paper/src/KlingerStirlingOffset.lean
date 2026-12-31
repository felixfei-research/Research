import KlingerStirlingSimplify

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PushyBethe

def offsetProduct (D C m : ℕ) : ℝ :=
  ∏ j∈Finset.range C, ((D*m+j+1:ℕ):ℝ)/(((D-1)*m+j+1:ℕ):ℝ)

theorem offset_choose_exact (D C m : ℕ) (hD : 1≤D) :
    ((C+D*m).choose m:ℝ)=((D*m).choose m:ℝ)*offsetProduct D C m := by
  induction C with
  | zero => simp [offsetProduct]
  | succ C ih =>
    have hm : m≤D*m := by simpa using Nat.mul_le_mul_right m hD
    have h1 : C+D*m-m=C+(D-1)*m := by rw [Nat.sub_mul,one_mul]; omega
    have h2 : C+1+D*m-m=C+(D-1)*m+1 := by omega
    rw [choose_factorial_real (by omega : m≤C+1+D*m),h2,
      show C+1+D*m=C+D*m+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    rw [offsetProduct,Finset.prod_range_succ,←mul_assoc]
    change _ = (((D*m).choose m:ℝ)*offsetProduct D C m)*_
    rw [←ih,
      choose_factorial_real (by omega : m≤C+D*m),h1]
    push_cast
    field_simp
    ring

theorem offset_ratio_tendsto (D j : ℕ) (hD : 2≤D) :
    Tendsto (fun m : ℕ => ((D*m+j+1:ℕ):ℝ)/(((D-1)*m+j+1:ℕ):ℝ)) atTop
      (𝓝 ((D:ℝ)/((D:ℝ)-1))) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat ((j:ℝ)+1)
  have hd : (2:ℝ)≤D := by exact_mod_cast hD
  have h1 : Tendsto (fun m : ℕ=>(D:ℝ)+((j:ℝ)+1)/m) atTop (𝓝 (D:ℝ)) := by
    simpa using tendsto_const_nhds.add ht
  have h2 : Tendsto (fun m : ℕ=>(D:ℝ)-1+((j:ℝ)+1)/m) atTop (𝓝 ((D:ℝ)-1)) := by
    simpa using tendsto_const_nhds.add ht
  apply (h1.div h2 (by linarith)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  change ((D:ℝ)+((j:ℝ)+1)/m)/((D:ℝ)-1+((j:ℝ)+1)/m)=_
  push_cast [Nat.cast_sub (by omega : 1≤D)]
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  field_simp
  ring

theorem offset_product_asymptotic (D C : ℕ) (hD : 2≤D) :
    (fun m : ℕ=>offsetProduct D C m) ~[atTop] (fun _=>((D:ℝ)/((D:ℝ)-1))^C) := by
  have hd : (2:ℝ)≤D := by exact_mod_cast hD
  have hd0 : (0:ℝ)<D-1 := by linarith
  apply (isEquivalent_const_iff_tendsto (by positivity : ((D:ℝ)/((D:ℝ)-1))^C≠0)).mpr
  simpa only [offsetProduct,Finset.prod_const,Finset.card_range] using tendsto_finset_prod (Finset.range C) (fun j _=>offset_ratio_tendsto D j hD)

theorem prefactor_asymptotic (D C : ℕ) (hD : 0<D) :
    (fun m : ℕ => (C:ℝ)/((C+D*m:ℕ):ℝ)) ~[atTop]
      (fun m => (C:ℝ)/((D:ℝ)*(m:ℝ))) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have h1 : Tendsto (fun m : ℕ=>(D:ℝ)+(C:ℝ)/m) atTop (𝓝 (D:ℝ)) := by
    simpa using tendsto_const_nhds.add ht
  have h2 : (fun m : ℕ=>1/((D:ℝ)+(C:ℝ)/m)) ~[atTop] (fun _=>1/(D:ℝ)) := by
    apply (isEquivalent_const_iff_tendsto (by positivity : (1:ℝ)/D≠0)).mpr
    exact tendsto_const_nhds.div h1 hd.ne'
  have h := (IsEquivalent.refl : (fun m : ℕ=>(C:ℝ)/m) ~[atTop] (fun m => (C:ℝ)/m)).mul h2
  have heL : (fun m : ℕ => (C:ℝ)/m*(1/((D:ℝ)+(C:ℝ)/m))) =ᶠ[atTop]
      (fun m => (C:ℝ)/((C+D*m:ℕ):ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    push_cast
    have hm' : (0:ℝ)<m := by exact_mod_cast hm
    field_simp
    ring
  have heR : (fun m : ℕ => (C:ℝ)/m*(1/(D:ℝ))) =ᶠ[atTop]
      (fun m => (C:ℝ)/((D:ℝ)*(m:ℝ))) := by
    filter_upwards [] with m
    ring
  exact (h.congr_left heL).congr_right heR

#print axioms offset_choose_exact
#print axioms offset_product_asymptotic
#print axioms prefactor_asymptotic
end PushyBethe
