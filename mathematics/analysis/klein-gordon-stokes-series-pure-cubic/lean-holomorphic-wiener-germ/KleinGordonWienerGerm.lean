import KleinGordonAnalyticGerm
import Mathlib.Analysis.Normed.Lp.lpSpace

open scoped ENNReal NNReal
open Finset
namespace KGActual

abbrev Wiener := lp (fun _ : ℤ=>ℂ) (1:ℝ≥0∞)
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem finiteFourier_summable_norm (p : Fourier) : Summable (fun n : ℤ=>‖p n‖) := by
  apply summable_of_finite_support
  apply Set.Finite.subset p.support.finite_toSet
  intro n hn
  change n∈p.support
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hn (by simp [hz])

noncomputable def toWiener (p : Fourier) : Wiener := ⟨fun n=>p n,by
  apply (memℓp_gen_iff (p:= (1:ℝ≥0∞)) (by simp)).mpr
  simpa using finiteFourier_summable_norm p⟩

theorem toWiener_apply (p : Fourier) (n : ℤ) : toWiener p n=p n := rfl

theorem toWiener_norm (p : Fourier) : ‖toWiener p‖=fourierL1 p := by
  rw [lp.norm_eq_tsum_rpow (p:=(1:ℝ≥0∞)) (by simp)]
  simp only [ENNReal.toReal_one,Real.rpow_one,div_one,toWiener_apply]
  unfold fourierL1
  exact tsum_eq_sum (fun n hn=>by simp [Finsupp.notMem_support_iff.mp hn])

noncomputable def actualWienerSeries (c : ℕ→ℂ) : FormalMultilinearSeries ℂ ℂ Wiener :=
  fun m=>ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (toWiener (constructedBorel c m))

theorem actualWienerSeries_norm (c : ℕ→ℂ) (m : ℕ) :
    ‖actualWienerSeries c m‖=fourierL1 (constructedBorel c m) := by
  rw [actualWienerSeries,ContinuousMultilinearMap.norm_mkPiRing,toWiener_norm]

theorem actualWienerSeries_monomial (c : ℕ→ℂ) (m : ℕ) (z : ℂ) :
    actualWienerSeries c m (fun _=>z)=z^m • toWiener (constructedBorel c m) := by
  simp [actualWienerSeries,ContinuousMultilinearMap.mkPiRing_apply]

/-- The exact all-degree normalized Borel coefficients have a genuine
holomorphic germ as a function into the complete Wiener ℓ¹ Fourier space. -/
theorem actual_wiener_holomorphic_germ (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    NormalizedBorel c (constructedBorel c) ∧
      0<(actualWienerSeries c).radius ∧
      HasFPowerSeriesOnBall (actualWienerSeries c).sum (actualWienerSeries c) 0 (actualWienerSeries c).radius := by
  obtain ⟨B,R,hB,hR,h⟩ := constructedBorel_geometric_bound c C q hC hq hc
  let r : ℝ≥0 := ⟨1/R,by positivity⟩
  have hr : 0<r := by exact_mod_cast (by positivity : 0<1/R)
  have hp : (r:ℝ≥0∞)≤(actualWienerSeries c).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ B
    intro m
    rw [actualWienerSeries_norm]
    refine (mul_le_mul_of_nonneg_right (h m) (by positivity)).trans_eq ?_
    change B*R^m*(1/R)^m=B
    have hr0 : R≠0 := by linarith
    have hr1 : R*(1/R)=1 := by field_simp
    rw [mul_assoc,←mul_pow,hr1,one_pow,mul_one]
  have hp' : 0<(actualWienerSeries c).radius := lt_of_lt_of_le (by exact_mod_cast hr) hp
  exact ⟨actual_normalized_borel_exists c hc3,hp',(actualWienerSeries c).hasFPowerSeriesOnBall hp'⟩

end KGActual

#print axioms KGActual.toWiener_norm
#print axioms KGActual.actual_wiener_holomorphic_germ
