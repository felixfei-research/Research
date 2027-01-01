import RobinGenericSignDefinite
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X]
set_option maxHeartbeats 1000000

theorem Lp_positive_inner_ne_zero (m : Measure X) (hm : m univ≠0) (u v : Lp ℝ 2 m)
    (hu : ∀ᵐ z ∂m,0<u z) (hv : ∀ᵐ z ∂m,0<v z) : ⟪u,v⟫_ℝ≠0 := by
  intro h
  have hInt : Integrable (fun z=>u z*v z) m := (Lp.memLp u).integrable_mul (q:=2) (Lp.memLp v)
  have h0 : 0≤ᵐ[m] fun z=>u z*v z := by
    filter_upwards [hu,hv] with z hz hz'
    exact mul_nonneg hz.le hz'.le
  have hEq : (∫ z,u z*v z ∂m)=0 := by
    rw [MeasureTheory.L2.inner_def] at h
    simpa [mul_comm] using h
  have hAE := (integral_eq_zero_iff_of_nonneg_ae h0 hInt).mp hEq
  have hf : ∀ᵐ z ∂m,False := by
    filter_upwards [hu,hv,hAE] with z ha hb hc
    exact (mul_pos ha hb).ne' hc
  have H := ae_iff.mp hf
  simp only [not_false_eq_true,Set.setOf_true] at H
  exact hm H

theorem Lp_sign_inner_ne_zero (m : Measure X) (hm : m univ≠0) (u v : Lp ℝ 2 m)
    (hu : (∀ᵐ z ∂m,0<u z) ∨ (∀ᵐ z ∂m,u z<0))
    (hv : (∀ᵐ z ∂m,0<v z) ∨ (∀ᵐ z ∂m,v z<0)) : ⟪u,v⟫_ℝ≠0 := by
  have hneg (w : Lp ℝ 2 m) (hw : ∀ᵐ z ∂m,w z<0) : ∀ᵐ z ∂m,0<(-w) z := by
    filter_upwards [hw,Lp.coeFn_neg w] with z hz h
    rw [h,Pi.neg_apply]
    exact neg_pos.mpr hz
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact Lp_positive_inner_ne_zero m hm u v hu hv
  · intro h
    have H:=Lp_positive_inner_ne_zero m hm u (-v) hu (hneg v hv)
    exact H (by rw [inner_neg_right,h,neg_zero])
  · intro h
    have H:=Lp_positive_inner_ne_zero m hm (-u) v (hneg u hu) hv
    exact H (by rw [inner_neg_left,h,neg_zero])
  · intro h
    have H:=Lp_positive_inner_ne_zero m hm (-u) (-v) (hneg u hu) (hneg v hv)
    exact H (by rw [inner_neg_left,inner_neg_right,h,neg_zero,neg_zero])

theorem prefix_top_gap_of_sign (m : Measure X) (hm : m univ≠0) (J : H→L[ℝ]Lp ℝ 2 m)
    (P : EndoEigenPrefix J 2)
    (hSign : ∀ x : H, x≠0→endoGram J x=P.μ 0•x→
      ((∀ᵐ z ∂m,0<J x z) ∨ (∀ᵐ z ∂m,J x z<0))) :
    P.μ 1<P.μ 0 := by
  have hLe := endo_eigen_prefix_antitone P (by decide : (0:Fin 2)≤1)
  apply lt_of_le_of_ne hLe
  intro h
  have h0 : P.v 0≠0 := P.orthonormal.ne_zero 0
  have h1 : P.v 1≠0 := P.orthonormal.ne_zero 1
  have H := Lp_sign_inner_ne_zero m hm (J (P.v 0)) (J (P.v 1))
    (hSign _ h0 (P.eigen 0)) (hSign _ h1 (by rw [P.eigen 1,h]))
  apply H
  rw [←endo_gram_inner J,P.eigen 1,real_inner_smul_right,P.orthonormal.inner_eq_zero (by decide : (0:Fin 2)≠1),mul_zero]

#print axioms Lp_sign_inner_ne_zero
#print axioms prefix_top_gap_of_sign
end RobinFull
