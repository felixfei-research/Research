import LLLEigenspacePhysicalForm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace LLLCharge
noncomputable section
open MeasureTheory Filter

theorem torusTheta_chart_measurable {a L : ℝ} (hL : 1≤L) (l : ℤ) :
    Measurable (fun x : ℝ × ℝ => torusTheta a L l x.1 x.2) := by
  have H (n : ℤ) : Continuous (fun x : ℝ × ℝ => thetaSummand a L l n x.1 x.2) := by
    unfold thetaSummand
    simp_rw [oscillator_zero_explicit]
    fun_prop
  unfold torusTheta
  apply Measurable.const_mul
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
    (fun s => (continuous_finset_sum _ (fun n _ => H n)).measurable)
  apply tendsto_pi_nhds.mpr
  intro x
  have S : Summable (fun n : ℤ => ‖thetaSummand a L l n x.1 x.2‖) := by
    simpa only [thetaSummand_norm,sub_sub] using theta_orbit_summable hL (x.1-(l:ℝ)*a)
  exact S.of_norm.hasSum

theorem torusTheta_chart_bounded {a L : ℝ} (hL : 1≤L) (l : ℤ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x ∈ Set.Ioc (0:ℝ) L, ∀ y : ℝ, ‖torusTheta a L l x y‖≤C := by
  obtain ⟨G,hG⟩ := alias_uniform_sum (by norm_num : (0:ℝ)<1/4)
  have h0 : |(0:ℝ)|≤L/2 := by simp; linarith
  obtain ⟨hg,hGbound⟩ := hG L 0 hL h0
  let C := Real.exp ((L+|(l:ℝ)*a|)^2/2)/Real.sqrt (Real.sqrt Real.pi)
  have hC : 0≤C := by dsimp [C]; positivity
  have hGn : 0≤G := (tsum_nonneg (fun n => by unfold gridTerm; positivity)).trans hGbound
  refine ⟨‖((Real.sqrt L:ℝ):ℂ)⁻¹‖*C*G,by positivity,?_⟩
  intro x hx y
  have hx1 : |x-(l:ℝ)*a|≤L+|(l:ℝ)*a| := by
    calc
      |x-(l:ℝ)*a| ≤ |x|+|(l:ℝ)*a| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_pos hx.1]; exact add_le_add_right hx.2 _
  have h2 : (x-(l:ℝ)*a)^2≤(L+|(l:ℝ)*a|)^2 := by
    rw [← sq_abs (x-(l:ℝ)*a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx1 _
  have T (n : ℤ) : ‖thetaSummand a L l n x y‖≤C*gridTerm (1/4) L 0 n := by
    rw [thetaSummand_norm,oscillator_zero_explicit,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold C gridTerm
    rw [div_mul_eq_mul_div,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ((n:ℝ)*L/2-(x-(l:ℝ)*a))]
  have S := Summable.of_nonneg_of_le (fun n => norm_nonneg (thetaSummand a L l n x y)) T
    (hg.mul_left C)
  unfold torusTheta
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_tsum_le_tsum_norm S).trans ?_
  exact (S.tsum_le_tsum T (hg.mul_left C)).trans (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hGbound hC)

theorem actual_squareChartRows (m : ℕ) {a L : ℝ} (hL : 1≤L) :
    squareChartRows m a L := by
  intro q u v
  obtain ⟨C,hC,HC⟩ := torusTheta_chart_bounded hL (centeredResidue u) (a:=a)
  obtain ⟨D,hD,HD⟩ := torusTheta_chart_bounded hL (centeredResidue v) (a:=a)
  have hMeas : Measurable (thetaFourierPhase a q) := by unfold thetaFourierPhase; fun_prop
  have H : Measurable (fun x : ℝ × ℝ => star (torusTheta a L (centeredResidue u) x.1 x.2) *
      thetaFourierPhase a q x * torusTheta a L (centeredResidue v) x.1 x.2) := by
    have Cnj : Measurable (fun z : ℂ => star z) := Complex.continuous_conj.measurable
    exact ((Cnj.comp (torusTheta_chart_measurable hL _)).mul hMeas).mul
      (torusTheta_chart_measurable hL _)
  apply Integrable.of_bound H.aestronglyMeasurable (C*D)
  have hAE : ∀ᵐ x ∂squareChartMeasure L, x.1 ∈ Set.Ioc (0:ℝ) L := by
    unfold squareChartMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Filter.Eventually.of_forall (fun _ => hx)
  filter_upwards [hAE] with x hx
  rw [norm_mul,norm_mul,norm_star,show ‖thetaFourierPhase a q x‖=1 from
    theta_character_norm q.1 q.2 a x.1 x.2,mul_one]
  exact mul_le_mul (HC x.1 hx x.2) (HD x.1 hx x.2) (norm_nonneg _) hC

end
end LLLCharge
