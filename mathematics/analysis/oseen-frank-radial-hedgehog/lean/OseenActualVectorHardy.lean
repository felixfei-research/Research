import OseenActualRadialHardy
import OseenActualCartesianTraceIBP
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability
def W (v:V→V) (x:V) : V := matVec (jet v x) (radial x)
def Z (v:V→V) (x:V) : V := fun i=>radialQuotient (fun y=>v y i) x
def compactCore (v:V→V) : Prop :=
  (∀ i,ContDiff ℝ 2 (fun y=>v y i)) ∧
  (∀ i,HasCompactSupport (fun y=>v y i)) ∧ (∀ i,nearZero (fun y=>v y i))

theorem W_component (v:V→V) (x:V) (i:Fin 3) :
    W v x i=radialDerivative (fun y=>v y i) x := rfl

theorem W_cont (v:V→V) (h:compactCore v) (i:Fin 3) :
    Continuous (fun x=>W v x i) :=
  radialDerivative_cont _ ((h.1 i).of_le (by norm_num)) (h.2.2 i)
theorem W_support (v:V→V) (h:compactCore v) (i:Fin 3) :
    HasCompactSupport (fun x=>W v x i) :=
  radialDerivative_support _ (h.2.1 i)
theorem Z_cont (v:V→V) (h:compactCore v) (i:Fin 3) :
    Continuous (fun x=>Z v x i) :=
  radialQuotient_cont _ (h.1 i).continuous (h.2.2 i)
theorem Z_support (v:V→V) (h:compactCore v) (i:Fin 3) :
    HasCompactSupport (fun x=>Z v x i) :=
  radialQuotient_support _ (h.2.1 i)

theorem dot_eq_sum (a b : V) : dot a b=∑ i:Fin 3,a i*b i := by
  simp [dot,Fin.sum_univ_three]

theorem actual_vector_hardy_cross (v:V→V) (h:compactCore v) :
    2*(∫ x,dot (W v x) (Z v x)) = -(∫ x,dot (Z v x) (Z v x)) := by
  simp_rw [dot_eq_sum]
  rw [integral_finset_sum _ (fun i _=>( (W_cont v h i).mul (Z_cont v h i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=fun x=>Z v x i) (W_support v h i))),
    integral_finset_sum _ (fun i _=>((Z_cont v h i).mul (Z_cont v h i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=fun x=>Z v x i) (Z_support v h i)))]
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [W_component,Z,pow_two] using
    actual_hardy_cross (fun y=>v y i) ((h.1 i).of_le (by norm_num)) (h.2.1 i) (h.2.2 i)

theorem actual_vector_radial_hardy (v:V→V) (h:compactCore v) :
    (1/4:ℝ)*(∫ x,dot (Z v x) (Z v x)) ≤ ∫ x,dot (W v x) (W v x) := by
  simp_rw [dot_eq_sum]
  rw [integral_finset_sum _ (fun i _=>((Z_cont v h i).mul (Z_cont v h i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=fun x=>Z v x i) (Z_support v h i))),
    integral_finset_sum _ (fun i _=>((W_cont v h i).mul (W_cont v h i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=fun x=>W v x i) (W_support v h i))),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa only [W_component,Z,pow_two] using
    actual_radial_hardy (fun y=>v y i) ((h.1 i).of_le (by norm_num)) (h.2.1 i) (h.2.2 i)

theorem dot_integrable (a b:V→V) (ha:∀ i,Continuous (fun x=>a x i)) (hb:∀ i,Continuous (fun x=>b x i))
    (hc:∀ i,HasCompactSupport (fun x=>a x i)) :
    Integrable (fun x=>dot (a x) (b x)) := by
  simp_rw [dot_eq_sum]
  exact integrable_finset_sum _ (fun i _=>((ha i).mul (hb i)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (f':=fun x=>b x i) (hc i)))

theorem actual_bend_square (v:V→V) (h:compactCore v) :
    (∫ x,dot (fun i=>W v x i+Z v x i) (fun i=>W v x i+Z v x i)) =
      ∫ x,dot (W v x) (W v x) := by
  have hc:=actual_vector_hardy_cross v h
  have hi:=dot_integrable (W v) (Z v) (W_cont v h) (Z_cont v h) (W_support v h)
  have hj:=dot_integrable (Z v) (Z v) (Z_cont v h) (Z_cont v h) (Z_support v h)
  have hk:=dot_integrable (W v) (W v) (W_cont v h) (W_cont v h) (W_support v h)
  have he (x:V):dot (fun i=>W v x i+Z v x i) (fun i=>W v x i+Z v x i) =
      dot (W v x) (W v x)+2*dot (W v x) (Z v x)+dot (Z v x) (Z v x) := by unfold dot;ring
  simp_rw [he]
  calc
   _ = (∫ x,dot (W v x) (W v x)+2*dot (W v x) (Z v x))+(∫ x,dot (Z v x) (Z v x)) :=
      integral_add (hk.add (hi.const_mul 2)) hj
   _ = _ := by rw [integral_add hk (hi.const_mul 2),integral_const_mul];linarith
#print axioms actual_vector_hardy_cross
#print axioms actual_vector_radial_hardy
#print axioms actual_bend_square
end OseenStability
