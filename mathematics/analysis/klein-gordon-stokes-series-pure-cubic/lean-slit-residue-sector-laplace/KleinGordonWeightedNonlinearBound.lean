import KleinGordonWeightedFoldBound

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

theorem rayGrowthWeight_lower (ν t : ℝ) (hν : 0≤ν) (ht : 0≤t) :
    1/4≤rayGrowthWeight ν t := by
  have hx : 0≤ν*t := mul_nonneg hν ht
  have he := Real.add_one_le_exp (ν*t/2)
  have he0 : 0≤ν*t/2+1 := by linarith
  have hs := (sq_le_sq₀ he0 (Real.exp_pos _).le).2 he
  rw [←Real.exp_nat_mul] at hs
  norm_num at hs
  have harg : 2*(ν*t/2)=ν*t := by ring
  rw [harg] at hs
  unfold rayGrowthWeight
  apply (le_div_iff₀ (pow_pos (by linarith) 2)).2
  nlinarith

theorem rayGrowthWeight_upper (ν t : ℝ) (hν : 0≤ν) (ht : 0≤t) :
    rayGrowthWeight ν t≤Real.exp (ν*t) := by
  unfold rayGrowthWeight
  exact div_le_self (Real.exp_nonneg _) (by nlinarith [mul_nonneg hν ht,sq_nonneg (ν*t)])

/-- Geometric summation of the entire actual nonlinearity under a
weighted finite-history bound, with a small uniform factor. -/
theorem rayNonlinear_weighted_bound (d : ℕ→ℂ) (A : ℝ) (hA : 1≤A)
    (hcoef : ∀ n,‖d n‖≤A^(n+1)) (f : ℝ→Wiener) (hfc : Causal f) (hcont : ContinuousOn f (Ici 0))
    (ν B T : ℝ) (hν : 0<ν) (hB : 0≤B)
    (hb : ∀ t∈Icc 0 T,‖f t‖≤B*rayGrowthWeight ν t)
    (hsmall : A*B*(4/ν)≤1/2) (t : ℝ) (ht : t∈Icc 0 T)
    (hsum : Summable (fun n=>‖d n • rayFold f (n+3) t‖)) :
    ‖rayNonlinear d f t‖≤2*B*(A*B*(4/ν))^2*rayGrowthWeight ν t := by
  let k := A*B*(4/ν)
  have hk : 0≤k := by unfold k;positivity
  have hk1 : k≤1/2 := hsmall
  have hklt : k<1 := by linarith
  have hterm (n : ℕ) : ‖d n • rayFold f (n+3) t‖≤(B*k^2*rayGrowthWeight ν t)*k^n := by
    rw [norm_smul]
    have hf := rayFold_weighted_bound f hfc hcont ν hν B T hB hb (n+2) t ht
    have hAc : A^(n+1)≤A^(n+2) := by
      calc
        _ = A^(n+1)*1 := by ring
        _ ≤ A^(n+1)*A := mul_le_mul_of_nonneg_left hA (by positivity)
        _ = _ := by rw [←pow_succ]
    calc
      _ ≤ A^(n+1)*(B^(n+2+1)*(4/ν)^(n+2)*rayGrowthWeight ν t) :=
        mul_le_mul (hcoef n) hf (norm_nonneg _) (by positivity)
      _ ≤ A^(n+2)*(B^(n+2+1)*(4/ν)^(n+2)*rayGrowthWeight ν t) :=
        mul_le_mul_of_nonneg_right hAc (mul_nonneg (by positivity) (rayGrowthWeight_nonnegative ν t))
      _ = _ := by unfold k; simp only [pow_add,pow_one,mul_pow];ring
  have hgeom := (summable_geometric_of_lt_one hk hklt).mul_left (B*k^2*rayGrowthWeight ν t)
  have hsumBound : (∑' n:ℕ,k^n)≤2 := by
    rw [tsum_geometric_of_lt_one hk hklt]
    exact (inv_le_iff_one_le_mul₀ (by linarith : 0<1-k)).2 (by linarith)
  unfold rayNonlinear
  calc
    _ ≤ ∑' n,‖d n • rayFold f (n+3) t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n,(B*k^2*rayGrowthWeight ν t)*k^n := hsum.tsum_le_tsum hterm hgeom
    _ = (B*k^2*rayGrowthWeight ν t)*(∑' n:ℕ,k^n) := tsum_mul_left
    _ ≤ (B*k^2*rayGrowthWeight ν t)*2 := mul_le_mul_of_nonneg_left hsumBound (mul_nonneg (by positivity) (rayGrowthWeight_nonnegative ν t))
    _ = _ := by unfold k;ring

end KGActual
#print axioms KGActual.rayNonlinear_weighted_bound
