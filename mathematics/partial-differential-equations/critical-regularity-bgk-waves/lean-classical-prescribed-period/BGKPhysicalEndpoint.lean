import BGKRealization

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory
open scoped SchwartzMap

theorem wave_neutral {F : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {T : ℝ}
    (hT : 0<T) (hW : ClassicalWave F E T) :
    (∫ x in (0:ℝ)..T, ∫ v, F x v) = T := by
  obtain ⟨_,_,_,hD,_,hP,_,_,_,hC,_,_⟩ := hW
  have Hd : Continuous (fun x => 1-∫ v, F x v) := by
    rw [show (fun x => 1-∫ v, F x v) = deriv E from funext (fun x => (hD x).deriv.symm)]
    exact (contDiff_one_iff_deriv.mp hC).2
  have Hr : Continuous (fun x => ∫ v, F x v) := by
    convert continuous_const.sub Hd using 1
    funext x
    change (∫ v, F x v) = 1-(1-(∫ v, F x v))
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hD x) (Hd.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (Hr.intervalIntegrable _ _)] at H
  have hE : E T=E 0 := by simpa using hP 0
  rw [hE,sub_self,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at H
  linarith

theorem wave_spatial_nonconstant {F : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {T : ℝ}
    (hT : 0<T) (hW : ClassicalWave F E T) : ∃ x v, F x v ≠ F 0 v := by
  by_contra! h
  have N := wave_neutral hT hW
  have heq : (fun x => ∫ v, F x v) = fun _ => ∫ v, F 0 v := by
    funext x
    simp_rw [h x]
  rw [heq,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at N
  have hN : (∫ v, F 0 v)=1 := by nlinarith
  obtain ⟨_,_,_,hD,_,_,⟨x,hx⟩,_,_,hC,hZ,_⟩ := hW
  have C (y : ℝ) : E y=E 0 := is_const_of_deriv_eq_zero
    ((contDiff_one_iff_deriv.mp hC).1) (fun z => by
      rw [(hD z).deriv]
      exact sub_eq_zero.mpr (by rw [show (∫ v, F z v)=(∫ v, F 0 v) from congrFun heq z,hN]))
    y 0
  simp_rw [C] at hZ
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hZ
  exact hx ((C x).trans ((mul_eq_zero.mp hZ).resolve_left hT.ne'))

theorem flattened_Schwartz_classical_BGK (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hp : ∀ v, 0<g v)
    (hm : (∫ v, g v)=1) (hLam : 0<dielectric g) (T : ℝ) (hT : 0<T) :
    ∃ F E, ClassicalWave F E T ∧ (∫ x in (0:ℝ)..T, ∫ v, F x v) = T ∧
      ∃ x v, F x v ≠ F 0 v := by
  obtain ⟨F,E,H⟩ := exact_prescribed_period g hq hf hp hm hLam T hT
  exact ⟨F,E,H,wave_neutral hT H,wave_spatial_nonconstant hT H⟩

end BGKEnergyOrbit
