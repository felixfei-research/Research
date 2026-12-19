import IntrinsicCriticalBalancedLeg
import CircleInfima

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff ENNReal

noncomputable section
namespace VirasoroCritical
open VirasoroDistance
open VirasoroCircleLift (intrinsicBottDistance projectCenter)

theorem criticalGrowth_comp_bound {l r b : ℝ} (hl : 0≤l) (hr : 0≤r) :
    criticalGrowth r (criticalGrowth l b) ≤ criticalGrowth (l+r) b := by
  unfold criticalGrowth
  rw [mul_add,Real.exp_add]
  have h := Real.one_le_exp (mul_nonneg Real.pi_pos.le hl)
  have hh := mul_le_mul_of_nonneg_right h hr
  nlinarith only [mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (Real.pi*r))]

theorem criticalGrowth_mono_length {l r b : ℝ} (hl : 0≤l) (hb : 0≤b) (hle : l≤r) :
    criticalGrowth l b ≤ criticalGrowth r b := by
  unfold criticalGrowth
  exact mul_le_mul (add_le_add_left hle _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle Real.pi_pos.le))
    (Real.exp_nonneg _) (add_nonneg hb (hl.trans hle))

theorem criticalGrowth_mono_radius (l : ℝ) {b c : ℝ} (h : b≤c) :
    criticalGrowth l b ≤ criticalGrowth l c :=
  mul_le_mul_of_nonneg_right (add_le_add_right h _) (Real.exp_nonneg _)

theorem central_path_original_balance {a b : CenterPoint}
    (P : CentralPath a b) (S : P.JointSmooth) :
    ∃ L : ℝ, 0≤L ∧ P.length (3/2)=ENNReal.ofReal L ∧
    logRadius b.1≤criticalGrowth L (logRadius a.1) ∧
    |b.2-a.2|≤L+Real.pi*L*criticalGrowth L (logRadius a.1) := by
  induction P with
  | nil a =>
    refine ⟨0,le_rfl,by simp [CentralPath.length],?_,?_⟩
    · simp [criticalGrowth]
    · simp
  | @step p z tail IH =>
    obtain ⟨l,hl,hpl,hb₁,hc₁⟩ := central_leg_original_balance p S.1
    obtain ⟨r,hr,htr,hb₂,hc₂⟩ := IH S.2
    let g := criticalGrowth (l+r) (logRadius p.start.1)
    have hG₁ : criticalGrowth l (logRadius p.start.1)≤g :=
      criticalGrowth_mono_length hl (logRadius_nonneg _) (le_add_of_nonneg_right hr)
    have hG₂ : criticalGrowth r (logRadius p.finish.1)≤g :=
      (criticalGrowth_mono_radius r hb₁).trans (criticalGrowth_comp_bound hl hr)
    refine ⟨l+r,add_nonneg hl hr,?_,hb₂.trans hG₂,?_⟩
    · change p.length (3/2) + tail.length (3/2) = _
      rw [hpl,htr,ENNReal.ofReal_add hl hr]
    · have h₁ := hc₁.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left hG₁ (mul_nonneg Real.pi_pos.le hl)) _)
      have h₂ := hc₂.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left hG₂ (mul_nonneg Real.pi_pos.le hr)) _)
      calc
        _ = |(z.2-p.finish.2)+(p.finish.2-p.start.2)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ (r+Real.pi*r*g)+(l+Real.pi*l*g) := add_le_add h₂ h₁
        _ = _ := by unfold g; ring

def SmoothLift.inverse (g : SmoothLift) : SmoothLift where
  f := g.inv
  inv := g.f
  leftInv := g.rightInv
  rightInv := g.leftInv
  smooth := g.smoothInv
  smoothInv := g.smooth
  jacPos x := by
    have H := ((g.smooth.differentiable (by simp) (g.inv x)).hasDerivAt.comp x
      (g.smoothInv.differentiable (by simp) x).hasDerivAt)
    change HasDerivAt (g.f ∘ g.inv) _ x at H
    rw [show g.f ∘ g.inv = id from funext g.rightInv] at H
    have h := H.unique (hasDerivAt_id x)
    apply pos_of_mul_pos_right ?_ (g.jacPos (g.inv x)).le
    rw [h]
    norm_num
  equivariant := SmoothLift.inv_turn g

theorem SmoothLift.right_inverse_id (g : SmoothLift) : g.rightComp (SmoothLift.inverse g)=SmoothLift.idLift :=
  SmoothLift.ext_f (funext g.rightInv)

theorem equal_circle_bott_correction (g h ψ : SmoothLift) (H : SameCircleLift g h) :
    bottCocycle g ψ=bottCocycle h ψ := by
  obtain ⟨n,hn⟩ := H
  have hg : g.ell=h.ell := by
    funext x
    unfold SmoothLift.ell
    have he : g.f = fun y => h.f y + n • turn := funext hn
    rw [he,deriv_add_const]
  simp [bottCocycle,hg]

theorem critical_cycle_same_projection_positive {φ : CircleEndpoint} {A B : ℝ} (hAB : A≠B) :
    0<smoothCycleBottDistance (3/2) φ φ A B := by
  obtain ⟨ε,hε,hK⟩ := positive_radius_from_center_bound (C := Real.pi) (sub_ne_zero.mpr hAB.symm)
  refine (ENNReal.ofReal_pos.mpr hε).trans_le ?_
  refine le_iInf fun g => le_iInf fun h => le_iInf fun f => ?_
  let ψ := SmoothLift.inverse g.val
  let C := -A-bottCocycle g.val ψ
  let q := f.val.translate ψ C
  have hq : q.JointSmooth := f.property.translate ψ C
  obtain ⟨L,hL,hqL,_,hBnd⟩ := central_path_original_balance q hq
  have hSame : SameCircleLift g.val h.val := Quotient.exact (g.property.trans h.property.symm)
  have heq := equal_circle_bott_correction g.val h.val ψ hSame
  have hStarts : logRadius ((CenterPoint.translate (g.val,A) ψ C).1)=0 := by
    change logRadius (g.val.rightComp ψ)=0
    rw [SmoothLift.right_inverse_id g.val,logRadius_id]
  rw [hStarts] at hBnd
  change |(B+bottCocycle h.val ψ+C)-(A+bottCocycle g.val ψ+C)| ≤ _ at hBnd
  rw [←heq,show (B+bottCocycle g.val ψ+C)-(A+bottCocycle g.val ψ+C)=B-A by ring] at hBnd
  have hF : |B-A|≤L+Real.pi*L^2*Real.exp (Real.pi*L) := by
    simpa [criticalGrowth,pow_two,mul_assoc] using hBnd
  have hE := hK L hL hF
  rw [CentralPath.translate_length] at hqL
  rw [hqL]
  exact ENNReal.ofReal_le_ofReal hE

#print axioms critical_cycle_same_projection_positive
end VirasoroCritical
