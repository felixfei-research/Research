import GWNoACPoisson
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open scoped ENNReal BigOperators
open Set MeasureTheory Finset
noncomputable section
namespace GWNoAC

def realLine : Set ℂ := {z | z.im=0}

theorem realLine_measurable : MeasurableSet realLine :=
  measurableSet_eq_fun Complex.continuous_im.measurable measurable_const

def mobius (v : ℝ) (z : ℂ) : ℂ := -((v:ℂ)+z)⁻¹

theorem mobius_im_zero (v : ℝ) (z : ℂ) : (mobius v z).im=0 ↔ z.im=0 := by
  have h : (mobius v z).im=z.im/Complex.normSq ((v:ℂ)+z) := by
    simp [mobius,Complex.inv_im,neg_div]
  rw [h,div_eq_zero_iff]
  constructor
  · rintro (h|h)
    · exact h
    · have hh : (v:ℂ)+z=0 := Complex.normSq_eq_zero.mp h
      have hz := congrArg Complex.im hh
      simpa using hz
  · exact Or.inl

theorem mobius_im_nonneg (v : ℝ) (z : ℂ) (hz : 0≤z.im) : 0≤(mobius v z).im := by
  have h : (mobius v z).im=z.im/Complex.normSq ((v:ℂ)+z) := by
    simp [mobius,Complex.inv_im,neg_div]
  rw [h]
  exact div_nonneg hz (Complex.normSq_nonneg _)

def jSumLaw (ν : Measure ℂ) (j : ℕ) : Measure ℂ :=
  Measure.map (fun z : Fin j→ℂ =>∑ i,z i) (Measure.pi (fun _ : Fin j=>ν))

def randomMobius (E : ℝ) (D : Measure ℝ) (ν : Measure ℂ) : Measure ℂ :=
  Measure.map (fun y : Prod ℝ ℂ =>mobius (E+y.1) y.2) (D.prod ν)

def cavityMixture (x E : ℝ) (D : Measure ℝ) (ν : Measure ℂ) : Measure ℂ :=
  Measure.sum fun j : ℕ=>conditionedWeight x j • randomMobius E D (jSumLaw ν j)

theorem measurable_random_mobius (E : ℝ) :
    Measurable (fun y : Prod ℝ ℂ =>mobius (E+y.1) y.2) := by
  unfold mobius
  fun_prop

theorem jSumLaw_nonneg (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν,0≤z.im) (j : ℕ) : ∀ᵐ z ∂jSumLaw ν j,0≤z.im := by
  have hS : Measurable (fun z : Fin j→ℂ =>∑ i,z i) := by fun_prop
  unfold jSumLaw
  rw [ae_map_iff hS.aemeasurable (measurableSet_le measurable_const Complex.continuous_im.measurable)]
  have hae (i : Fin j) : ∀ᵐ z : Fin j→ℂ ∂Measure.pi (fun _ : Fin j=>ν),0≤(z i).im :=
    ((measurePreserving_eval (μ:=fun _ : Fin j=>ν) i).quasiMeasurePreserving.ae hν)
  filter_upwards [ae_all_iff.mpr hae] with z hz
  have hEq : (∑ i,z i).im=∑ i,(z i).im := map_sum Complex.imAddGroupHom _ _
  rw [hEq]
  exact Finset.sum_nonneg (fun i _=>hz i)

theorem jSumLaw_mass_real (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν,0≤z.im) (j : ℕ) : jSumLaw ν j realLine=(ν realLine)^j := by
  have hS : Measurable (fun z : Fin j→ℂ =>∑ i,z i) := by fun_prop
  unfold jSumLaw
  rw [Measure.map_apply hS realLine_measurable]
  let A := Set.pi Set.univ (fun _ : Fin j=>realLine)
  have hae (i : Fin j) : ∀ᵐ z : Fin j→ℂ ∂Measure.pi (fun _ : Fin j=>ν),0≤(z i).im :=
    ((measurePreserving_eval (μ:=fun _ : Fin j=>ν) i).quasiMeasurePreserving.ae hν)
  have he : ((fun z : Fin j→ℂ =>∑ i,z i) ⁻¹' realLine) =ᵐ[Measure.pi (fun _ : Fin j=>ν)] A := by
    filter_upwards [ae_all_iff.mpr hae] with z hz
    apply propext
    change (∑ i,z i).im=0 ↔ ∀ i∈(Set.univ : Set (Fin j)),(z i).im=0
    have hEq : (∑ i,z i).im=∑ i,(z i).im := map_sum Complex.imAddGroupHom _ _
    rw [hEq]
    simpa only [Set.mem_univ,Finset.mem_univ,true_implies] using
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hz i) : (∑ i,(z i).im)=0 ↔ ∀ i∈(Finset.univ : Finset (Fin j)),(z i).im=0)
  rw [measure_congr he]
  exact (Measure.pi_pi _ _).trans (by simp)

theorem randomMobius_mass_real (E : ℝ) (D : Measure ℝ) [IsProbabilityMeasure D]
    (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    randomMobius E D ν realLine=ν realLine := by
  unfold randomMobius
  rw [Measure.map_apply (measurable_random_mobius E) realLine_measurable]
  have h : (fun y : Prod ℝ ℂ =>mobius (E+y.1) y.2) ⁻¹' realLine = Set.univ ×ˢ realLine := by
    ext y
    simp [realLine,mobius_im_zero]
  rw [h,Measure.prod_prod,measure_univ,one_mul]

theorem cavity_mass_real_fixed (x E : ℝ) (D : Measure ℝ) [IsProbabilityMeasure D]
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : ∀ᵐ z ∂ν,0≤z.im)
    (hLaw : ν=cavityMixture x E D ν) :
    ν realLine=∑' j : ℕ,conditionedWeight x j*(ν realLine)^j := by
  conv_lhs => rw [hLaw]
  rw [cavityMixture,Measure.sum_apply _ realLine_measurable]
  apply tsum_congr
  intro j
  letI : IsProbabilityMeasure (jSumLaw ν j) :=
    Measure.isProbabilityMeasure_map (show Measurable (fun z : Fin j→ℂ =>∑ i,z i) by fun_prop).aemeasurable
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [randomMobius_mass_real,jSumLaw_mass_real ν hν]

theorem cavity_real_or_upper (x E : ℝ) (hx : 0<x) (D : Measure ℝ) [IsProbabilityMeasure D]
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : ∀ᵐ z ∂ν,0≤z.im)
    (hLaw : ν=cavityMixture x E D ν) :
    (∀ᵐ z ∂ν,z.im=0) ∨ (∀ᵐ z ∂ν,0<z.im) := by
  rcases real_boundary_mass_zero_one x hx (ν realLine) prob_le_one (cavity_mass_real_fixed x E D ν hν hLaw) with h|h
  · right
    have hh : ∀ᵐ z ∂ν, z∉realLine := measure_eq_zero_iff_ae_notMem.mp h
    filter_upwards [hh,hν] with z hz hh
    exact lt_of_le_of_ne hh (Ne.symm hz)
  · left
    exact (mem_ae_iff_prob_eq_one realLine_measurable).mpr h

#print axioms cavity_mass_real_fixed
#print axioms cavity_real_or_upper
end GWNoAC
