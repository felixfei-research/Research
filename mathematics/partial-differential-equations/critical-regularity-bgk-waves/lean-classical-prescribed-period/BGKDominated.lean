import BGKProfile
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory Filter Set
open scoped Topology SchwartzMap

theorem schwartz_weight (g : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, ‖iteratedDeriv n g x‖ ≤ C/(1+x^2) := by
  let C := SchwartzMap.seminorm ℝ 0 n g + SchwartzMap.seminorm ℝ 2 n g
  refine ⟨C,add_nonneg (apply_nonneg ..) (apply_nonneg ..),fun x => ?_⟩
  have H0 := SchwartzMap.le_seminorm' ℝ 0 n g x
  have H2 := SchwartzMap.le_seminorm' ℝ 2 n g x
  simp only [pow_zero,one_mul] at H0
  rw [sq_abs] at H2
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+x^2)).mpr
  dsimp [C]
  simp only [Real.norm_eq_abs] at H0 H2 ⊢
  nlinarith

theorem flat_derivative_zero {g : ℝ → ℝ} {q w : ℝ}
    (hf : ∀ v, |v|<q → g v=g 0) (hw : |w|<q) : deriv g w = 0 := by
  have Ne : (fun _ : ℝ => g 0) =ᶠ[𝓝 w] g := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hw] with x hx
    exact (hf x hx).symm
  exact ((hasDerivAt_const w (g 0)).congr_of_eventuallyEq Ne.symm).deriv

theorem energy_weight_transfer {M : ℝ} (hM : 0≤M) {y v sign : ℝ} (hy : |y|≤M)
    (hs : |sign|=1) :
    1+v^2 ≤ (1+2*M)*(1+(sign*Real.sqrt (2*(v^2/2-y)))^2) := by
  have hss : sign^2=1 := by rw [← sq_abs,hs]; norm_num
  have hyu := (abs_le.mp hy).2
  by_cases hz : 0 ≤ 2*(v^2/2-y)
  · have H : (sign*Real.sqrt (2*(v^2/2-y)))^2 = 2*(v^2/2-y) := by
      rw [mul_pow,hss,one_mul,Real.sq_sqrt hz]
    rw [H]
    nlinarith [mul_nonneg (show 0≤2*M by linarith) hz]
  · have H : (sign*Real.sqrt (2*(v^2/2-y))) = 0 := by rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz),mul_zero]
    rw [H]
    nlinarith

theorem actual_profile_dominators (g : 𝓢(ℝ,ℝ)) {q M : ℝ}
    (hq : 0<q) (hM : 0≤M) (hf : ∀ v, |v|<q → g v=g 0) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ y v : ℝ, |y|≤M →
      ‖signedBranch g y v‖ ≤ C/(1+v^2) ∧
      ‖signedBranchD g y v‖ ≤ D/(1+v^2) := by
  obtain ⟨C,hC,h0⟩ := schwartz_weight g 0
  obtain ⟨D,hD,h1⟩ := schwartz_weight g 1
  refine ⟨(1+2*M)*C,(1+2*M)*(D/q),by positivity,by positivity,?_⟩
  intro y v hy
  let s : ℝ := if v<0 then -1 else 1
  let z : ℝ := v^2/2-y
  let w := s*Real.sqrt (2*z)
  have hs : |s|=1 := by dsimp [s]; split_ifs <;> norm_num
  have H := energy_weight_transfer (v:=v) hM hy hs
  change 1+v^2 ≤ _*(1+w^2) at H
  have cmp (A : ℝ) (hA : 0≤A) : A/(1+w^2) ≤ (1+2*M)*A/(1+v^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left H hA
  constructor
  · change ‖g w‖ ≤ _
    exact (by simpa using h0 w : ‖g w‖ ≤ C/(1+w^2)).trans (cmp C hC)
  · change ‖branchD g s z‖ ≤ _
    unfold branchD
    split_ifs with hz
    · simp only [norm_zero]; positivity
    by_cases hw : |w| < q
    · change ‖deriv g w*s/Real.sqrt (2*z)‖ ≤ _
      rw [flat_derivative_zero hf hw,zero_mul,zero_div,norm_zero]
      positivity
    · have hr : q ≤ Real.sqrt (2*z) := by
        have T : q ≤ |w| := le_of_not_gt hw
        simpa [w,abs_mul,hs,abs_of_nonneg (Real.sqrt_nonneg _)] using T
      change ‖deriv g w*s/Real.sqrt (2*z)‖ ≤ _
      rw [norm_div,norm_mul,Real.norm_eq_abs s,hs,mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have K := (show ‖deriv g w‖ ≤ D/(1+w^2) by simpa using h1 w)
      calc
        _ ≤ (D/(1+w^2))/Real.sqrt (2*z) := div_le_div_of_nonneg_right K (Real.sqrt_nonneg _)
        _ ≤ (D/(1+w^2))/q :=
          div_le_div_of_nonneg_left (by positivity) hq hr
        _ = (D/q)/(1+w^2) := by ring
        _ ≤ _ := cmp (D/q) (by positivity)
end BGKEnergyOrbit
