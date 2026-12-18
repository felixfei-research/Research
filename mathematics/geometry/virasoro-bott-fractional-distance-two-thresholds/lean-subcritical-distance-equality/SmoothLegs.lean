import SmoothParametric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

def SmoothExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → ℝ) : Prop :=
  ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ EqOn F f S

theorem SmoothExt.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} (h : SmoothExt S f) (he : EqOn f g S) : SmoothExt S g := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨F,hF,e.trans he⟩

theorem SmoothExt.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} (h : SmoothExt S f) (j : SmoothExt S g) :
    SmoothExt S (fun x => f x + g x) := by
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨G,hG,d⟩ := j
  exact ⟨fun x => F x+G x,hF.add hG,fun x hx => congrArg₂ (·+·) (e hx) (d hx)⟩

theorem SmoothExt.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} (h : SmoothExt S f) (j : SmoothExt S g) :
    SmoothExt S (fun x => f x * g x) := by
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨G,hG,d⟩ := j
  exact ⟨fun x => F x*G x,hF.mul hG,fun x hx => congrArg₂ (·*·) (e hx) (d hx)⟩

theorem SmoothExt.of_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} (h : ContDiff ℝ ∞ f) : SmoothExt S f := ⟨f,h,fun _ _ => rfl⟩

theorem SmoothExt.comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set E} {T : Set G}
    {f : G → ℝ} {g : E → G} (h : SmoothExt T f) (hg : ContDiff ℝ ∞ g) (hm : MapsTo g S T) :
    SmoothExt S (f ∘ g) := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨F ∘ g,hF.comp hg,fun x hx => e (hm hx)⟩

theorem SmoothExt.circleIntegral {a : ℝ} {f : ℝ × ℝ → ℝ}
    (h : SmoothExt (Icc 0 a ×ˢ (univ : Set ℝ)) f) :
    SmoothExt (Icc 0 a) (fun t => ∫ x in (0:ℝ)..turn, f (t,x)) := by
  obtain ⟨F,hF,e⟩ := h
  refine ⟨fun t => ∫ x in 0..turn, F (t,x),integral_circle_contDiff hF,?_⟩
  intro t ht
  exact intervalIntegral.integral_congr (fun x _ => e ⟨ht,mem_univ x⟩)

theorem SmoothExt.primitive {a : ℝ} {f : ℝ → ℝ} (h : SmoothExt (Icc 0 a) f) :
    SmoothExt (Icc 0 a) (fun t => ∫ x in (0:ℝ)..t, f x) := by
  obtain ⟨F,hF,e⟩ := h
  let P (t : ℝ) := ∫ x in (0:ℝ)..t, F x
  have DP (t : ℝ) : HasDerivAt P (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable ..)
      hF.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuous.continuousAt
  refine ⟨P,contDiff_infty_iff_deriv.mpr ⟨fun t => (DP t).differentiableAt,?_⟩,?_⟩
  · rw [show deriv P = F from funext fun t => (DP t).deriv]
    exact hF
  · intro t ht
    exact intervalIntegral.integral_congr (fun x hx => e (by
      rw [uIcc_of_le ht.1] at hx
      exact ⟨hx.1,hx.2.trans ht.2⟩))

structure BaseLeg.JointSmooth (p : BaseLeg) : Prop where
  liftExt : SmoothExt (Icc 0 p.duration ×ˢ (univ : Set ℝ)) (fun q => (p.lift q.1).f q.2)
  logExt : SmoothExt (Icc 0 p.duration ×ˢ (univ : Set ℝ)) (fun q => (p.lift q.1).ell q.2)
  logTimeExt : SmoothExt (Icc 0 p.duration ×ˢ (univ : Set ℝ)) (fun q => p.ellT q.1 q.2)
  logSpaceExt : SmoothExt (Icc 0 p.duration ×ˢ (univ : Set ℝ)) (fun q => p.ellX q.1 q.2)

structure CentralLeg.JointSmooth (p : CentralLeg) : Prop where
  baseSmooth : p.base.JointSmooth
  centerExt : SmoothExt (Icc 0 p.base.duration) p.A

theorem BaseLeg.JointSmooth.drift {p : BaseLeg} (h : p.JointSmooth) :
    SmoothExt (Icc 0 p.duration) p.drift := by
  unfold BaseLeg.drift centerDrift
  exact (SmoothExt.of_global contDiff_const).mul ((h.logTimeExt.mul h.logSpaceExt).circleIntegral)

theorem BaseLeg.JointSmooth.horizontal {p : BaseLeg} (h : p.JointSmooth) (A : ℝ) :
    (p.horizontal A).JointSmooth :=
  ⟨h,(SmoothExt.of_global contDiff_const).add h.drift.primitive⟩

#print axioms BaseLeg.JointSmooth.horizontal

theorem BaseLeg.JointSmooth.reverse {p : BaseLeg} (h : p.JointSmooth) : p.reverse.JointSmooth := by
  let R (q : ℝ × ℝ) := (p.duration - q.1,q.2)
  have hR : ContDiff ℝ ∞ R := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo R (Icc 0 p.reverse.duration ×ˢ (univ : Set ℝ)) (Icc 0 p.duration ×ˢ univ) :=
    fun _ h => ⟨reverse_mem_Icc h.1,h.2⟩
  refine ⟨h.liftExt.comp hR hm,h.logExt.comp hR hm,?_,h.logSpaceExt.comp hR hm⟩
  obtain ⟨U,hU,e⟩ := h.logTimeExt.comp hR hm
  exact ⟨fun q => -U q,hU.neg,fun q hq => congrArg Neg.neg (e hq)⟩

theorem BaseLeg.JointSmooth.right {p : BaseLeg} (h : p.JointSmooth) (ψ : SmoothLift) :
    (p.compRight ψ).JointSmooth := by
  let R (q : ℝ × ℝ) := (q.1, ψ.f q.2)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk (ψ.smooth.comp contDiff_snd)
  have hm : MapsTo R (Icc 0 (p.compRight ψ).duration ×ˢ (univ : Set ℝ))
      (Icc 0 p.duration ×ˢ univ) := fun _ h => ⟨h.1,mem_univ _⟩
  refine ⟨h.liftExt.comp hR hm, ?_, h.logTimeExt.comp hR hm,?_⟩
  · exact ((h.logExt.comp hR hm).add (SmoothExt.of_global (ψ.ell_smooth.comp contDiff_snd))).congr
      (fun q _ => (SmoothLift.rightComp_ell (p.lift q.1) ψ q.2).symm)
  · exact ((h.logSpaceExt.comp hR hm).mul (SmoothExt.of_global
      ((contDiff_infty_iff_deriv.mp ψ.smooth).2.comp contDiff_snd))).add (SmoothExt.of_global
      ((contDiff_infty_iff_deriv.mp ψ.ell_smooth).2.comp contDiff_snd))

theorem BaseLeg.JointSmooth.rightCocycle {p : BaseLeg} (h : p.JointSmooth) (ψ : SmoothLift) :
    SmoothExt (Icc 0 p.duration) (p.rightCocycle ψ) := by
  let R (q : ℝ × ℝ) := (q.1, ψ.f q.2)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk (ψ.smooth.comp contDiff_snd)
  have hm : MapsTo R (Icc 0 p.duration ×ˢ (univ : Set ℝ))
      (Icc 0 p.duration ×ˢ univ) := fun _ h => ⟨h.1,mem_univ _⟩
  unfold BaseLeg.rightCocycle bottCocycle
  exact (SmoothExt.of_global contDiff_const).mul (((h.logExt.comp hR hm).mul (SmoothExt.of_global
      ((contDiff_infty_iff_deriv.mp ψ.ell_smooth).2.comp contDiff_snd))).circleIntegral)

theorem CentralLeg.JointSmooth.right {p : CentralLeg} (h : p.JointSmooth) (ψ : SmoothLift) :
    (p.compRight ψ).JointSmooth :=
  ⟨h.baseSmooth.right ψ,h.centerExt.add (h.baseSmooth.rightCocycle ψ)⟩

theorem CentralLeg.JointSmooth.shift {p : CentralLeg} (h : p.JointSmooth) (B : ℝ) :
    (p.shift B).JointSmooth := ⟨h.baseSmooth,h.centerExt.add (SmoothExt.of_global contDiff_const)⟩

theorem CentralLeg.JointSmooth.reverse {p : CentralLeg} (h : p.JointSmooth) :
    p.reverse.JointSmooth :=
  ⟨h.baseSmooth.reverse,h.centerExt.comp (contDiff_const.sub contDiff_id)
    (fun _ ht => reverse_mem_Icc ht)⟩

#print axioms CentralLeg.JointSmooth.right
