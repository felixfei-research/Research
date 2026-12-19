import LifshitzSpectralConcentration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L1Space.Integrable
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

lemma normalized_overlap_le_local_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u χ τ : X→ℝ} {P : Set X} (hP : MeasurableSet P)
    (hU : MemLp u 2 μ) (hT : MemLp τ 2 μ) (hχU : MemLp (fun x=>χ x*u x) 2 μ)
    (hχ : ∀ x, |χ x|≤1) (hχP : ∀ x∉P,χ x=0)
    (hτ : (∫ x,(τ x)^2 ∂μ)=1) :
    (∫ x,χ x*u x*τ x ∂μ)^2 ≤ ∫ x in P,(u x)^2 ∂μ := by
  let f := fun x=>χ x*u x
  let q := ∫ x,f x*τ x ∂μ
  have hs {g : X→ℝ} (h : MemLp g 2 μ) :
      Integrable (fun x=>(g x)^2) μ := by
    have H := h.integrable_mul h
    simpa only [Pi.mul_apply,pow_two] using H
  have hi : Integrable (fun x=>f x*τ x) μ := hχU.integrable_mul hT
  have hsq : (∫ x,(f x-q*τ x)^2 ∂μ)= (∫ x,(f x)^2 ∂μ)-q^2 := by
    have he : (fun x=>(f x-q*τ x)^2) =
        (fun x=>((f x)^2-(2*q)*(f x*τ x))+q^2*(τ x)^2) := by funext x; ring
    rw [he]
    change (∫ x,((fun x=>(f x)^2)-(fun x=>(2*q)*(f x*τ x))+(fun x=>q^2*(τ x)^2)) x ∂μ)=_
    rw [integral_add' ((hs hχU).sub (hi.const_mul _)) ((hs hT).const_mul _),
      integral_sub' (hs hχU) (hi.const_mul _),integral_const_mul,integral_const_mul,hτ]
    change _-2*q*q+q^2*1=_
    ring
  have hq : q^2≤∫ x,(f x)^2 ∂μ := sub_nonneg.mp (hsq ▸ integral_nonneg (fun x=>sq_nonneg (f x-q*τ x)))
  have hPt (x : X) : (f x)^2≤ P.indicator (fun y=>(u y)^2) x := by
    by_cases hx : x∈P
    · rw [indicator_of_mem hx]
      change (χ x*u x)^2≤(u x)^2
      rw [mul_pow,←sq_abs (χ x)]
      have hcc : |χ x|^2≤1 := pow_le_one₀ (n:=2) (abs_nonneg _) (hχ x)
      exact mul_le_of_le_one_left (sq_nonneg _) hcc
    · rw [indicator_of_notMem hx]
      simp [f,hχP x hx]
  have hI := integral_mono (hs hχU) ((hs hU).indicator hP) hPt
  rw [integral_indicator hP] at hI
  exact hq.trans hI

/-- From the actual localized component overlap to the mass of the
original normalized eigenfunction outside the physical block. -/
theorem actual_block_exterior_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u χ τ : X→ℝ} {P : Set X} (hP : MeasurableSet P)
    (hU : MemLp u 2 μ) (hT : MemLp τ 2 μ) (hχU : MemLp (fun x=>χ x*u x) 2 μ)
    (hχ : ∀ x, |χ x|≤1) (hχP : ∀ x∉P,χ x=0)
    (hu : (∫ x,(u x)^2 ∂μ)=1) (hτ : (∫ x,(τ x)^2 ∂μ)=1)
    {d : ℝ} (hproj : 1-d≤(∫ x,χ x*u x*τ x ∂μ)^2) :
    (∫ x in Pᶜ,(u x)^2 ∂μ)≤d := by
  have hMass := hproj.trans (normalized_overlap_le_local_mass μ hP hU hT hχU hχ hχP hτ)
  have I : Integrable (fun x=>(u x)^2) μ := by
    simpa only [Pi.mul_apply,pow_two] using hU.integrable_mul hU
  have hsum := integral_add_compl hP I
  rw [hu] at hsum
  linarith

noncomputable def barycentreCoord {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u coord : X→ℝ) : ℝ := ∫ x,coord x*(u x)^2 ∂μ

lemma actual_barycentre_near_block {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u coord : X→ℝ} {P : Set X} (hP : MeasurableSet P)
    (hU : MemLp u 2 μ) (hMeas : Measurable coord) (hu : (∫ x,(u x)^2 ∂μ)=1)
    {c b z : ℝ} (hc : c∈Icc (0:ℝ) 1) (hb : 0≤b)
    (hCoord : ∀ᵐ x ∂μ,coord x∈Icc (0:ℝ) 1)
    (hPcoord : ∀ x∈P,|coord x-c|≤b)
    (hOutside : (∫ x in Pᶜ,(u x)^2 ∂μ)≤z) :
    |barycentreCoord μ u coord-c|≤b+z := by
  have I : Integrable (fun x=>(u x)^2) μ := by
    simpa only [Pi.mul_apply,pow_two] using hU.integrable_mul hU
  have hm : ∀ᵐ x ∂μ,|coord x-c|≤1 := hCoord.mono (fun x hx=>abs_le.mpr ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩)
  have hi : Integrable (fun x=>coord x*(u x)^2) μ := I.mono'
    (hMeas.aestronglyMeasurable.mul I.aestronglyMeasurable)
    (hCoord.mono fun x hx=>by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hx.1]
      have he : ‖(u x)^2‖=(u x)^2 := Real.norm_of_nonneg (sq_nonneg _)
      rw [he]; exact mul_le_of_le_one_left (sq_nonneg _) hx.2)
  have hEq : barycentreCoord μ u coord-c=(∫ x,(coord x-c)*(u x)^2 ∂μ) := by
    have hf : (fun x=>(coord x-c)*(u x)^2)=(fun x=>coord x*(u x)^2-c*(u x)^2) := by funext x; ring
    rw [barycentreCoord,hf,integral_sub hi (I.const_mul c),integral_const_mul,hu,mul_one]
  rw [hEq,←Real.norm_eq_abs]
  have hL := norm_integral_le_integral_norm (μ:=μ) (fun x=>(coord x-c)*(u x)^2)
  refine hL.trans ?_
  let f := fun x=>‖(coord x-c)*(u x)^2‖
  have hfi : Integrable f μ := by simpa only [f,sub_mul] using (hi.sub (I.const_mul c)).norm
  have hPmain : ∫ x in P, f x ∂μ≤b*(∫ x in P,(u x)^2 ∂μ) := by
    rw [←integral_const_mul]
    apply setIntegral_mono_on hfi.integrableOn (I.const_mul b).integrableOn hP
    intro x hx
    dsimp [f]
    rw [abs_mul,abs_of_nonneg (sq_nonneg (u x))]
    exact mul_le_mul_of_nonneg_right (hPcoord x hx) (sq_nonneg _)
  have hPC : ∫ x in Pᶜ, f x ∂μ≤∫ x in Pᶜ,(u x)^2 ∂μ := by
    apply integral_mono_ae hfi.integrableOn I.integrableOn
    filter_upwards [ae_restrict_of_ae hm] with x hx
    dsimp [f]
    rw [abs_mul,abs_of_nonneg (sq_nonneg (u x))]
    exact mul_le_of_le_one_left (sq_nonneg _) hx
  rw [←integral_add_compl hP hfi]
  have hmassP : (∫ x in P,(u x)^2 ∂μ)≤1 := by
    have hmassC := integral_nonneg (μ:=μ.restrict Pᶜ) (fun x=>sq_nonneg (u x))
    have htot := integral_add_compl hP I
    rw [hu] at htot
    linarith
  linarith only [hPmain,hPC,hOutside,mul_le_of_le_one_right hb hmassP]

section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Normalize by total volume and use the local elliptic unit-ball
estimate. A true maximizer must be within one unit of the matched block. -/
theorem actual_maximum_near_block (μ : Measure X) [IsFiniteMeasure μ]
    {u : X→ℝ} {P : Set X} (hU : MemLp u 2 μ) {x₀ : X}
    (hmax : ∀ x,(u x)^2≤(u x₀)^2) (hu : (∫ x,(u x)^2 ∂μ)=1)
    {C z : ℝ} (hC : 0≤C) (hSmall : C*z*μ.real univ<1)
    (hElliptic : (u x₀)^2≤C*(∫ x in ball x₀ 1,(u x)^2 ∂μ))
    (hOutside : (∫ x in Pᶜ,(u x)^2 ∂μ)≤z) :
    ∃ x∈P,dist x x₀<1 := by
  by_contra hn
  push_neg at hn
  have hs : ball x₀ 1⊆Pᶜ := fun x hx hp=>not_lt_of_ge (hn x hp) hx
  have hI : Integrable (fun x=>(u x)^2) μ := by
    simpa only [Pi.mul_apply,pow_two] using hU.integrable_mul hU
  have hBall := setIntegral_mono_set hI.integrableOn
    (ae_of_all _ (fun x=>sq_nonneg (u x))) (Eventually.of_forall hs)
  have hLocal : (u x₀)^2≤C*z :=
    hElliptic.trans (mul_le_mul_of_nonneg_left (hBall.trans hOutside) hC)
  have hh := integral_mono hI (integrable_const ((u x₀)^2)) hmax
  rw [hu,integral_const,smul_eq_mul] at hh
  have hh' := mul_le_mul_of_nonneg_left hLocal (show 0≤μ.real univ from measureReal_nonneg)
  linarith only [hSmall,hh,hh']

end Metric
end LifshitzEnergy
