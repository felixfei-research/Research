import SemidiskGraphComposition
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def zeroProbe (δ x:ℝ) := δ^2*x/(x^2+δ^2)
def zeroProbeDeriv (δ x:ℝ) := δ^2*(δ^2-x^2)/(x^2+δ^2)^2

theorem zeroProbe_contDiff {δ:ℝ} (hδ:0<δ) : ContDiff ℝ ∞ (zeroProbe δ) := by
  unfold zeroProbe
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x=>by positivity)

theorem zeroProbe_zero (δ:ℝ) : zeroProbe δ 0=0 := by simp [zeroProbe]

theorem zeroProbe_deriv {δ:ℝ} (hδ:0<δ) (x:ℝ) : HasDerivAt (zeroProbe δ) (zeroProbeDeriv δ x) x := by
  have H:=((hasDerivAt_id x).const_mul (δ^2)).div ((hasDerivAt_pow 2 x).add_const (δ^2)) (by positivity)
  convert H using 1
  · unfold zeroProbeDeriv; simp only [id_eq, Nat.cast_ofNat, show (2:ℕ)-1=1 by decide,pow_one]; ring

theorem zeroProbe_deriv_le {δ:ℝ} (hδ:0<δ) (x:ℝ) : |zeroProbeDeriv δ x|≤1 := by
  have hp:0<x^2+δ^2:=by positivity
  rw [zeroProbeDeriv,abs_div,abs_mul,abs_of_nonneg (sq_nonneg δ),abs_of_nonneg (sq_nonneg (x^2+δ^2))]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  rw [one_mul]
  have h:|δ^2-x^2|≤x^2+δ^2 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg δ),abs_of_nonneg (sq_nonneg x)];ring_nf;exact le_rfl)
  calc δ^2*|δ^2-x^2|≤δ^2*(x^2+δ^2) := mul_le_mul_of_nonneg_left h (sq_nonneg δ)
       _≤(x^2+δ^2)^2 := by nlinarith [mul_nonneg (sq_nonneg x) hp.le]

theorem zeroProbe_lip {δ:ℝ} (hδ:0<δ) (x y:ℝ) : |zeroProbe δ x-zeroProbe δ y|≤|x-y| := by
  have H := lipschitzWith_of_nnnorm_deriv_le (C:=1) ((zeroProbe_contDiff hδ).differentiable (by simp))
    (fun z=>by
      change ‖deriv (zeroProbe δ) z‖≤(1:ℝ)
      rw [(zeroProbe_deriv hδ z).deriv,Real.norm_eq_abs]
      exact zeroProbe_deriv_le hδ z)
  simpa [Real.dist_eq] using H.dist_le_mul x y

theorem zeroProbe_abs_le {δ:ℝ} (hδ:0<δ) (x:ℝ) : |zeroProbe δ x|≤|x| := by
  have H:=zeroProbe_lip hδ x 0
  simpa [zeroProbe_zero] using H

theorem zeroProbe_tendsto (x:ℝ) : Tendsto (fun n=>zeroProbe (absDelta n) x) atTop (𝓝 0) := by
  by_cases hx:x=0
  · simp [hx,zeroProbe_zero,tendsto_const_nhds]
  · unfold zeroProbe
    have H0:=absDelta_tendsto.pow 2
    have H1 : Tendsto (fun n=>x^2+absDelta n^2) atTop (𝓝 (x^2)) := by simpa using tendsto_const_nhds.add H0
    simpa using (H0.mul_const x).div H1 (pow_ne_zero _ hx)

theorem zeroProbe_deriv_tendsto (x:ℝ) :
    Tendsto (fun n=>zeroProbeDeriv (absDelta n) x) atTop (𝓝 (if x=0 then 1 else 0)) := by
  by_cases hx:x=0
  · subst x
    have h(n:ℕ):zeroProbeDeriv (absDelta n) 0=1 := by
      unfold zeroProbeDeriv
      field_simp [(absDelta_pos n).ne'];ring
    simp [h,tendsto_const_nhds]
  · rw [if_neg hx]
    unfold zeroProbeDeriv
    have H0:=absDelta_tendsto.pow 2
    have H1 : Tendsto (fun n=>x^2+absDelta n^2) atTop (𝓝 (x^2)) := by simpa using tendsto_const_nhds.add H0
    have H2 : Tendsto (fun n=>absDelta n^2-x^2) atTop (𝓝 (-x^2)) := by simpa using H0.sub tendsto_const_nhds
    simpa using (H0.mul H2).div (H1.pow 2) (pow_ne_zero _ (pow_ne_zero _ hx))

#print axioms zeroProbe_deriv
#print axioms zeroProbe_lip
#print axioms zeroProbe_tendsto
#print axioms zeroProbe_deriv_tendsto
end SemidiskPhysical
