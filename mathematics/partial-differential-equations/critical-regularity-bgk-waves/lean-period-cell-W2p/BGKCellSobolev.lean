import BGKRescaledJets
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology

theorem classical_spatial_fderiv {F : ℝ → ℝ → ℝ}
    (h : Differentiable ℝ (fun z : ℝ×ℝ => F z.1 z.2)) (z : ℝ×ℝ) :
    spatialD F z.1 z.2 = fderiv ℝ (fun z : ℝ×ℝ => F z.1 z.2) z (1,0) := by
  have K : HasDerivAt (fun t : ℝ => (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have T := (h z).hasFDerivAt.comp_hasDerivAt_of_eq z.1 K (by cases z; rfl)
  exact T.deriv

theorem classical_velocity_fderiv {F : ℝ → ℝ → ℝ}
    (h : Differentiable ℝ (fun z : ℝ×ℝ => F z.1 z.2)) (z : ℝ×ℝ) :
    velocityD F z.1 z.2 = fderiv ℝ (fun z : ℝ×ℝ => F z.1 z.2) z (0,1) := by
  have K : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have T := (h z).hasFDerivAt.comp_hasDerivAt_of_eq z.2 K (by cases z; rfl)
  exact T.deriv

theorem spatial_contDiff {F : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (h : ContDiff ℝ (n+1) (fun z : ℝ×ℝ => F z.1 z.2)) :
    ContDiff ℝ n (fun z : ℝ×ℝ => spatialD F z.1 z.2) := by
  simp_rw [classical_spatial_fderiv (h.differentiable (by simp))]
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

theorem velocity_contDiff {F : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (h : ContDiff ℝ (n+1) (fun z : ℝ×ℝ => F z.1 z.2)) :
    ContDiff ℝ n (fun z : ℝ×ℝ => velocityD F z.1 z.2) := by
  simp_rw [classical_velocity_fderiv (h.differentiable (by simp))]
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

theorem classical_jets_continuous {F : ℝ → ℝ → ℝ}
    (h : ContDiff ℝ 2 (fun z : ℝ×ℝ => F z.1 z.2)) (i : Fin 6) :
    Continuous (fun z : ℝ×ℝ => classicalJets F z.1 z.2 i) := by
  have hs : ContDiff ℝ 1 (fun z : ℝ×ℝ => spatialD F z.1 z.2) := spatial_contDiff h
  have hv : ContDiff ℝ 1 (fun z : ℝ×ℝ => velocityD F z.1 z.2) := velocity_contDiff h
  have hss : ContDiff ℝ 0 (fun z : ℝ×ℝ => spatialD (spatialD F) z.1 z.2) := spatial_contDiff hs
  have hsv : ContDiff ℝ 0 (fun z : ℝ×ℝ => velocityD (spatialD F) z.1 z.2) := velocity_contDiff hs
  have hvv : ContDiff ℝ 0 (fun z : ℝ×ℝ => velocityD (velocityD F) z.1 z.2) := velocity_contDiff hv
  fin_cases i
  · exact h.continuous
  · exact hs.continuous
  · exact hv.continuous
  · exact hss.continuous
  · exact hsv.continuous
  · exact hvv.continuous

theorem periodic_deriv_scalar {f : ℝ → ℝ} {T : ℝ}
    (hd : Differentiable ℝ f) (hp : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have H := (hd (x+T)).hasDerivAt.comp x ((hasDerivAt_id x).add_const T)
  have H' : HasDerivAt f (deriv f (x+T)) x := by
    rwa [show f ∘ (fun y : ℝ => id y+T)=f from funext hp,mul_one] at H
  exact H'.deriv.symm

theorem classical_jets_periodic {F : ℝ → ℝ → ℝ} {T : ℝ}
    (hF : ContDiff ℝ 2 (fun z : ℝ×ℝ => F z.1 z.2))
    (hP : Function.Periodic F T) (v : ℝ) (i : Fin 6) :
    Function.Periodic (fun x => classicalJets F x v i) T := by
  have xSlice {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
      (h : ContDiff ℝ n (fun z : ℝ×ℝ => f z.1 z.2)) (hn : 1≤n) (v : ℝ) :
      Differentiable ℝ (fun x => f x v) := by
    exact (h.differentiable hn).comp ((differentiable_id).prodMk (differentiable_const v))
  have SP : Function.Periodic (spatialD F) T := by
    intro x
    funext w
    exact periodic_deriv_scalar (xSlice hF (by norm_num) w)
      (fun y => congrFun (hP y) w) x
  have VP : Function.Periodic (velocityD F) T := by
    intro x
    funext w
    exact congrArg (fun f : ℝ→ℝ => deriv f w) (hP x)
  have hs : ContDiff ℝ 1 (fun z : ℝ×ℝ => spatialD F z.1 z.2) := spatial_contDiff hF
  fin_cases i
  · exact fun x => congrFun (hP x) v
  · exact fun x => congrFun (SP x) v
  · exact fun x => congrFun (VP x) v
  · exact periodic_deriv_scalar (xSlice hs le_rfl v) (fun x => congrFun (SP x) v)
  · exact fun x => congrArg (fun f : ℝ→ℝ => deriv f v) (SP x)
  · exact fun x => congrArg (fun f : ℝ→ℝ => deriv f v) (VP x)

def cellJetPower (F G : ℝ → ℝ → ℝ) (T p : ℝ) (i : Fin 6) : ℝ :=
  ∫ x in (0:ℝ)..T, ∫ v, |classicalJets F x v i-classicalJets G x v i|^p

theorem cellJetPower_bounded {F G : ℝ → ℝ → ℝ} {T p ε : ℝ} {i : Fin 6}
    (hF : ContDiff ℝ 2 (fun z : ℝ×ℝ => F z.1 z.2))
    (hG : ContDiff ℝ 2 (fun z : ℝ×ℝ => G z.1 z.2)) (hT : 0<T) (hε : 0≤ε)
    (HB : ∀ x, (∫ v, |classicalJets F x v i-classicalJets G x v i|^p) ≤ ε) :
    IntervalIntegrable (fun x => ∫ v, |classicalJets F x v i-classicalJets G x v i|^p) volume 0 T ∧
      0 ≤ cellJetPower F G T p i ∧ cellJetPower F G T p i ≤ ε*T := by
  let J := fun z : ℝ×ℝ => |classicalJets F z.1 z.2 i-classicalJets G z.1 z.2 i|^p
  let W := fun x : ℝ => ∫ v : ℝ, J (x,v)
  have hJ : Measurable J :=
    ((continuous_abs.measurable.comp ((classical_jets_continuous hF i).measurable.sub
      (classical_jets_continuous hG i).measurable)).pow_const _)
  have hW : StronglyMeasurable W := hJ.stronglyMeasurable.integral_prod_right'
  have hpW (x : ℝ) : 0≤W x := integral_nonneg fun v => Real.rpow_nonneg (abs_nonneg _) _
  have HW : ∀ x, ‖W x‖≤ε := fun x => (Real.norm_of_nonneg (hpW x)).trans_le (HB x)
  have hi : IntervalIntegrable W volume 0 T := IntervalIntegrable.mono_fun' (f:=W)
    (g := fun _ => ε) (continuous_const.intervalIntegrable 0 T)
    hW.aestronglyMeasurable (ae_of_all _ HW)
  refine ⟨hi,intervalIntegral.integral_nonneg hT.le (fun x _ => hpW x),?_⟩
  have B := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=ε)
    (f:=W) (fun x _ => HW x)
  rw [abs_of_nonneg (sub_nonneg.mpr hT.le),sub_zero] at B
  exact (Real.le_norm_self _).trans B
end BGKEnergyOrbit

namespace BGKEnergyOrbit
open Set MeasureTheory

def cylinder (T : ℝ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioc 0 T)).prod volume

def jetPowerDensity (F G : ℝ → ℝ → ℝ) (p : ℝ) (i : Fin 6) (z : ℝ×ℝ) : ℝ :=
  |classicalJets F z.1 z.2 i-classicalJets G z.1 z.2 i|^p

theorem actual_cylinder_jet {F G : ℝ → ℝ → ℝ} {T p ε : ℝ} {i : Fin 6}
    (hF : ContDiff ℝ 2 (fun z : ℝ×ℝ => F z.1 z.2))
    (hG : ContDiff ℝ 2 (fun z : ℝ×ℝ => G z.1 z.2)) (hT : 0<T) (hε : 0≤ε)
    (hW : ∀ x, Integrable (fun v => jetPowerDensity F G p i (x,v)) ∧
      (∫ v, jetPowerDensity F G p i (x,v))≤ε) :
    Integrable (jetPowerDensity F G p i) (cylinder T) ∧
      (∫ z, jetPowerDensity F G p i z ∂cylinder T) ≤ ε*T := by
  have hJ : Measurable (jetPowerDensity F G p i) :=
    ((continuous_abs.measurable.comp ((classical_jets_continuous hF i).measurable.sub
      (classical_jets_continuous hG i).measurable)).pow_const _)
  have ⟨HI,_,HB⟩ := cellJetPower_bounded (i:=i) (p:=p) hF hG hT hε (fun x => (hW x).2)
  have HH : Integrable (jetPowerDensity F G p i) (cylinder T) := by
    apply (integrable_prod_iff hJ.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (hW x).1,?_⟩
    simpa only [cylinder,jetPowerDensity,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using HI.1
  refine ⟨HH,?_⟩
  rw [cylinder,integral_prod _ HH]
  have H : cellJetPower F G T p i = ∫ x, (∫ y, jetPowerDensity F G p i (x,y)) ∂(volume.restrict (Ioc 0 T)) :=
    intervalIntegral.integral_of_le hT.le
  exact H ▸ HB
end BGKEnergyOrbit
