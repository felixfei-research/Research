import TFIMActualSpinCovariance

namespace SignedTFIM
open scoped BigOperators Topology

theorem cycleCovariance_square_sum {M : ℕ} [NeZero M] (η γ δ : ℝ)
    (hη : 0 < η) (hγ : 0 ≤ γ) (hγlt : γ < 2*η) (hδ : 0 < δ)
    (C : ZMod M → ZMod M → ℝ) (k : ZMod M)
    (hC : ∀ j, |C k j| ≤ Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ))) :
    δ*(∑ j, (C k j)^2 * Real.exp (2*cycleWeightLog k γ δ j)) ≤
       4*cycleWeightedRow (2*η) (2*γ) δ := by
  have hc (j : ZMod M) : |(C k j)^2/2| ≤ Real.exp (-2*(2*η)*((j-k).val*δ))+
      Real.exp (-2*(2*η)*((M-(j-k).val : ℕ)*δ)) := by
    let u := Real.exp (-2*η*((j-k).val*δ))
    let v := Real.exp (-2*η*((M-(j-k).val : ℕ)*δ))
    have hu : 0 < u := Real.exp_pos _
    have hv : 0 < v := Real.exp_pos _
    have hsq : (C k j)^2 ≤ (u+v)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC j) 2
    have hU : Real.exp (-2*(2*η)*((j-k).val*δ))=u^2 := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hV : Real.exp (-2*(2*η)*((M-(j-k).val : ℕ)*δ))=v^2 := by
      dsimp [v]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [abs_of_nonneg (by positivity),hU,hV]
    nlinarith [sq_nonneg (u-v)]
  have H := sumWeightedCycle_row (2*η) (2*γ) δ (by positivity) (by positivity)
    (by linarith) hδ (fun x y => (C x y)^2/2) k k hc
  have hxW : cycleWeightLog k (2*γ) δ k=0 := by simp [cycleWeightLog,cycleDistFromOrigin]
  have hWj (j : ZMod M) : cycleWeightLog k (2*γ) δ j=2*cycleWeightLog k γ δ j := by
    unfold cycleWeightLog
    ring
  have H1 : (∑ j, (C k j)^2 * Real.exp (2*cycleWeightLog k γ δ j)) ≤
      (∑ j, 4*(|(C k j)^2/2| * Real.cosh
        (cycleWeightLog k (2*γ) δ k-cycleWeightLog k (2*γ) δ j))) := by
    apply Finset.sum_le_sum
    intro j _
    rw [hxW,hWj,zero_sub,Real.cosh_neg,abs_of_nonneg (by positivity)]
    have hx : Real.exp (2*cycleWeightLog k γ δ j) ≤ 2*Real.cosh (2*cycleWeightLog k γ δ j) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(2*cycleWeightLog k γ δ j))]
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (C k j))]
  calc
    _ ≤ δ*(∑ j, 4*(|(C k j)^2/2| * Real.cosh
        (cycleWeightLog k (2*γ) δ k-cycleWeightLog k (2*γ) δ j))) :=
      mul_le_mul_of_nonneg_left H1 hδ.le
    _ = 4*(δ*(∑ j, |(C k j)^2/2| * Real.cosh
        (cycleWeightLog k (2*γ) δ k-cycleWeightLog k (2*γ) δ j))) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num)

theorem cycleInverseWeight_triangle {M : ℕ} [NeZero M]
    (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (k j l : ZMod M) :
    Real.exp (-2*cycleWeightLog l γ δ j) ≤
      Real.exp (-2*cycleWeightLog l γ δ k)*Real.exp (2*cycleWeightLog k γ δ j) := by
  have h := cycleDist_add_le (k-j) (j-l)
  rw [show k-j+(j-l)=k-l by ring,show k-j= -(j-k) by ring,cycleDist_neg] at h
  rw [← Real.exp_add,Real.exp_le_exp]
  have hc : (cycleDistFromOrigin (k-l):ℝ) ≤ cycleDistFromOrigin (j-k)+cycleDistFromOrigin (j-l) := by exact_mod_cast h
  have HH := mul_le_mul_of_nonneg_right hc (mul_nonneg hγ hδ)
  dsimp [cycleWeightLog]
  nlinarith

theorem cycleObservableGradient_L2 {M : ℕ} [NeZero M] (η γ δ : ℝ)
    (hη : 0 < η) (hγ : 0 ≤ γ) (hγlt : γ < 2*η) (hδ : 0 < δ)
    (C : ZMod M → ZMod M → ℝ) (k l : ZMod M) (g : ZMod M → ℝ) (osc : ℝ)
    (hC : ∀ j, |C k j| ≤ Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)))
    (hg : ∀ j, (g j)^2 ≤ δ*osc^2*(C k j)^2/4) :
    (∑ j, (g j)^2*Real.exp (-2*cycleWeightLog l γ δ j)) ≤
      osc^2*cycleWeightedRow (2*η) (2*γ) δ*Real.exp (-2*cycleWeightLog l γ δ k) := by
  let Q := Real.exp (-2*cycleWeightLog l γ δ k)
  let U := fun j => Real.exp (2*cycleWeightLog k γ δ j)
  have H (j : ZMod M) : (g j)^2*Real.exp (-2*cycleWeightLog l γ δ j) ≤
      (δ*osc^2*(C k j)^2/4)*(Q*U j) :=
    mul_le_mul (hg j) (cycleInverseWeight_triangle γ δ hγ hδ.le k j l) (Real.exp_pos _).le (by positivity)
  apply (Finset.sum_le_sum (fun j _ => H j)).trans
  have E : (∑ j, δ*osc^2*(C k j)^2/4*(Q*U j)) =
    osc^2*Q/4*(δ*(∑ j,(C k j)^2*U j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [E]
  have H' := mul_le_mul_of_nonneg_left (cycleCovariance_square_sum η γ δ hη hγ hγlt hδ C k hC)
    (show 0 ≤ osc^2*Q/4 by dsimp [Q]; positivity)
  calc
    _ ≤ osc^2*Q/4*(4*cycleWeightedRow (2*η) (2*γ) δ) := H'
    _ = _ := by ring

#print axioms cycleObservableGradient_L2
end SignedTFIM
