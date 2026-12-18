import GibbsFullDivergence
open scoped BigOperators
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

def configurationShiftEquiv : Configuration ≃ᵐ Configuration where
  toFun := shift
  invFun := fun x j=>x (j-1)
  left_inv := fun x=>by funext j; simp [shift]
  right_inv := fun x=>by funext j; simp [shift]
  measurable_toFun := configuration_shift_continuous.measurable
  measurable_invFun := measurable_pi_iff.mpr (fun j=>measurable_pi_apply (j-1))

theorem orbit_translate_preserving (ν : Measure Configuration) (hν : MeasurePreserving shift ν ν)
    (n : ℕ) : MeasurePreserving (fun x : Configuration=>fun j : ℤ=>x (j-(n:ℤ))) ν ν := by
  have hs : MeasurePreserving configurationShiftEquiv.symm ν ν :=
    MeasurePreserving.symm configurationShiftEquiv hν
  have hIt (n : ℕ) : (configurationShiftEquiv.symm : Configuration → Configuration)^[n] =
      (fun x : Configuration=>fun j : ℤ=>x (j-(n:ℤ))) := by
    induction n with
    | zero => funext x j; simp
    | succ n ih =>
      funext x j
      rw [Function.iterate_succ_apply']
      change ((configurationShiftEquiv.symm : Configuration→Configuration)^[n] x) (j-1) = _
      rw [ih]
      apply congrArg x
      omega
  simpa only [← hIt n] using hs.iterate n

noncomputable def symmetrizedOrbitDensity (d : OrbitTerm) (x : Configuration) : ℝ :=
  (∑ i : d.supp, orbitLocal d (fun j=>x (j-(i.val:ℤ))))/d.supp.card

theorem symmetrizedOrbit_integral_eq_anchored (d : OrbitTerm) (ν : Measure Configuration)
    [IsProbabilityMeasure ν] (hν : MeasurePreserving shift ν ν) :
    (∫ x,symmetrizedOrbitDensity d x ∂ν) = ∫ x,orbitLocal d x ∂ν := by
  let g (i : d.supp) (x : Configuration) := orbitLocal d (fun j=>x (j-(i.val:ℤ)))
  have hi (i : d.supp) : Integrable (g i) ν := by
    have hmeas : Measurable (g i) :=
      (orbitLocal_measurable d).comp (orbit_translate_preserving ν hν i.val).measurable
    exact Integrable.of_bound hmeas.aestronglyMeasurable d.cap (Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs]
      exact d.le_cap _))
  have hh (i : d.supp) : (∫ x,g i x ∂ν) = ∫ x,orbitLocal d x ∂ν := by
    let T := fun x : Configuration=>fun j : ℤ=>x (j-(i.val:ℤ))
    have hp := orbit_translate_preserving ν hν i.val
    have he := integral_map (μ:=ν) hp.measurable.aemeasurable
      (orbitLocal_measurable d).aestronglyMeasurable
    change (∫ x,orbitLocal d x ∂ν.map T) = (∫ x,g i x ∂ν) at he
    rw [hp.map_eq] at he
    exact he.symm
  have hn : (d.supp.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr d.nonempty
  change (∫ x,(∑ i : d.supp, g i x) / (d.supp.card:ℝ) ∂ν) = _
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,integral_finset_sum _ (fun i _=>hi i)]
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  field_simp
#print axioms symmetrizedOrbit_integral_eq_anchored
end GibbsFit.Binary

