import TFIMDipoleDoubleBallExterior
import TFIMDipoleGaussianOffDiagonalLimit
import TFIMDipoleLocalCompactDerivative

namespace SignedTFIM
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable def dipoleCoulombFirst (x u : GaussianE) : ℝ := -⟪x,u⟫/‖x‖^3
theorem dipoleCoulombFirst_line (x u : GaussianE) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x+t • u‖⁻¹) (dipoleCoulombFirst x u) 0 := by
  have hn : ‖x+(0:ℝ) • u‖ ≠ 0 := by simpa using norm_ne_zero_iff.mpr hx
  have h := (pointDipole_norm_along x u hx).fun_inv hn
  have h' := h.differentiableAt.hasDerivAt
  rwa [pointCoulomb_first x u hx] at h'

theorem dipoleCoulombSecond_line (x u v : GaussianE) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => dipoleCoulombFirst (x+t • v) u) (gaussPhysicalDipole x u v) 0 := by
  have hn : ‖x+(0:ℝ) • v‖^3 ≠ 0 := by simpa using pow_ne_zero 3 (norm_ne_zero_iff.mpr hx)
  have hl := gaussLineInner x v u 0
  have h := hl.neg.div ((pointDipole_norm_along x v hx).pow 3) hn
  have h' : HasDerivAt (fun t : ℝ => dipoleCoulombFirst (x+t • v) u)
      (deriv (fun t : ℝ => dipoleCoulombFirst (x+t • v) u) 0) 0 :=
    h.differentiableAt.hasDerivAt
  unfold dipoleCoulombFirst at h'
  rw [pointCoulomb_second_explicit x u v hx] at h'
  unfold gaussPhysicalDipole
  rw [real_inner_comm v u]
  exact h'

theorem dipole_translate_line_hasDerivAt (f : GaussianE → ℝ) (x u : GaussianE) (t D : ℝ)
    (h : HasDerivAt (fun s : ℝ => f ((x+t • u)+s • u)) D 0) :
    HasDerivAt (fun s : ℝ => f (x+s • u)) D t := by
  have h' : HasDerivAt (fun s : ℝ => f ((x+t • u)+s • u)) D (t-t) := by simpa using h
  have hg : HasDerivAt (fun s : ℝ => s-t) 1 t :=
    ((hasDerivAt_id t).sub_const t)
  have hh := HasDerivAt.comp (h := fun s : ℝ => s-t) t h' hg
  have he (s : ℝ) : (x+t • u)+(s-t) • u = x+s • u := by
    rw [add_assoc, ← add_smul, show t+(s-t)=s by ring]
  have hfun : (fun s : ℝ => f ((x+t • u)+s • u)) ∘ (fun s : ℝ => s-t) =
      (fun s : ℝ => f (x+s • u)) := by
    funext s
    exact congrArg f (he s)
  rw [hfun, mul_one] at hh
  exact hh
#print axioms dipole_translate_line_hasDerivAt
#print axioms dipoleCoulombFirst_line
#print axioms dipoleCoulombSecond_line
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
theorem dipole_center_pair_ne (x : GaussianE) (r : ℝ) (hx : 2*r<‖x‖)
    (p : GaussianE × GaussianE) (hp : p ∈ closedBall (0:GaussianE) r ×ˢ closedBall (0:GaussianE) r) :
    (x-p.1)-p.2 ≠ 0 := by
  intro h
  have h1 : ‖p.1‖ ≤ r := by simpa [mem_closedBall, _root_.dist_eq_norm] using hp.1
  have h2 : ‖p.2‖ ≤ r := by simpa [mem_closedBall, _root_.dist_eq_norm] using hp.2
  have he : x=p.1+p.2 := by
    have h' := sub_eq_zero.mp h
    calc
      x = (x-p.1)+p.1 := by abel
      _ = p.1+p.2 := by rw [h']; abel
  have hb := norm_add_le p.1 p.2
  rw [← he] at hb
  linarith

noncomputable def dipoleCenteredScalar (r : ℝ) (q : GaussianE) : ℝ :=
  ∫ p in (closedBall (0:GaussianE) r) ×ˢ closedBall (0:GaussianE) r,
    ‖(q-p.1)-p.2‖⁻¹ ∂(volume.prod volume)
noncomputable def dipoleCenteredFirst (r : ℝ) (q u : GaussianE) : ℝ :=
  ∫ p in (closedBall (0:GaussianE) r) ×ˢ closedBall (0:GaussianE) r,
    dipoleCoulombFirst ((q-p.1)-p.2) u ∂(volume.prod volume)

theorem dipole_smeared_line_separated (x v : GaussianE) (r : ℝ) (hx : 2*r<‖x‖) :
    ∃ d > 0, ∀ t ∈ closedBall (0:ℝ) d, 2*r < ‖x+t • v‖ := by
  have hC : Continuous (fun t : ℝ => ‖x+t • v‖) := by fun_prop
  have ho : IsOpen {t : ℝ | 2*r < ‖x+t • v‖} := isOpen_lt continuous_const hC
  have hmem : (0:ℝ) ∈ {t : ℝ | 2*r < ‖x+t • v‖} := by
    change 2*r < ‖x+(0:ℝ) • v‖
    simpa using hx
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hmem)
  refine ⟨ε/2, by linarith, fun t ht => hsub ?_⟩
  rw [mem_closedBall] at ht
  exact mem_ball.mpr (by linarith)

theorem dipoleCentered_line (r : ℝ) (x u : GaussianE) (hx : 2*r < ‖x‖) :
    HasDerivAt (fun t : ℝ => dipoleCenteredScalar r (x+t • u)) (dipoleCenteredFirst r x u) 0 := by
  obtain ⟨d,hd,hq⟩ := dipole_smeared_line_separated x u r hx
  let K := (closedBall (0:GaussianE) r) ×ˢ closedBall (0:GaussianE) r
  let μ := (volume : Measure GaussianE).prod (volume : Measure GaussianE)
  let X (t : ℝ) (p : GaussianE × GaussianE) := ((x+t • u)-p.1)-p.2
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKm : MeasurableSet K := isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hμ : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hn (t : ℝ) (ht : t ∈ closedBall (0:ℝ) d) (p : GaussianE × GaussianE) (hp : p ∈ K) :
      X t p ≠ 0 := dipole_center_pair_ne _ r (hq t ht) p hp
  have hC : Continuous (fun q : ℝ × (GaussianE × GaussianE) => X q.1 q.2) := by
    unfold X
    fun_prop
  have hF : ContinuousOn (fun q : ℝ × (GaussianE × GaussianE) => ‖X q.1 q.2‖⁻¹)
      (closedBall (0:ℝ) d ×ˢ K) :=
    hC.norm.continuousOn.inv₀ (fun q h => norm_ne_zero_iff.mpr (hn q.1 h.1 q.2 h.2))
  have hF' : ContinuousOn (fun q : ℝ × (GaussianE × GaussianE) => dipoleCoulombFirst (X q.1 q.2) u)
      (closedBall (0:ℝ) d ×ˢ K) := by
    unfold dipoleCoulombFirst
    exact (hC.inner continuous_const).neg.continuousOn.div (hC.norm.pow 3).continuousOn
      (fun q h => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn q.1 h.1 q.2 h.2)))
  have hD (s : ℝ) (hs : s ∈ ball (0:ℝ) d) (p : GaussianE × GaussianE) (hp : p ∈ K) :
      HasDerivAt (fun t : ℝ => ‖X t p‖⁻¹) (dipoleCoulombFirst (X s p) u) s := by
    have he (t : ℝ) : X t p = ((x-p.1)-p.2)+t • u := by
      unfold X
      abel
    have h := dipoleCoulombFirst_line (X s p) u (hn s (ball_subset_closedBall hs) p hp)
    rw [he s] at h
    simp_rw [he]
    exact dipole_translate_line_hasDerivAt (fun q => ‖q‖⁻¹) ((x-p.1)-p.2) u s _ h
  have h := dipole_localCompact_derivative μ K hK hKm hμ (fun t p => ‖X t p‖⁻¹)
    (fun t p => dipoleCoulombFirst (X t p) u) 0 d hd hF hF' hD
  simpa only [dipoleCenteredScalar,dipoleCenteredFirst, K, μ, X, zero_smul, add_zero] using h
#print axioms dipoleCentered_line
theorem dipoleCentered_second_line (r : ℝ) (x u v : GaussianE) (hx : 2*r < ‖x‖) :
    HasDerivAt (fun t : ℝ => dipoleCenteredFirst r (x+t • v) u)
      (∫ p in closedBall (0:GaussianE) r ×ˢ closedBall (0:GaussianE) r,
        gaussPhysicalDipole ((x-p.1)-p.2) u v ∂(volume.prod volume)) 0 := by
  obtain ⟨d,hd,hq⟩ := dipole_smeared_line_separated x v r hx
  let K := (closedBall (0:GaussianE) r) ×ˢ closedBall (0:GaussianE) r
  let μ := (volume : Measure GaussianE).prod (volume : Measure GaussianE)
  let X (t : ℝ) (p : GaussianE × GaussianE) := ((x+t • v)-p.1)-p.2
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKm : MeasurableSet K := isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hμ : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hn (t : ℝ) (ht : t ∈ closedBall (0:ℝ) d) (p : GaussianE × GaussianE) (hp : p ∈ K) :
      X t p ≠ 0 := dipole_center_pair_ne _ r (hq t ht) p hp
  have hC : Continuous (fun q : ℝ × (GaussianE × GaussianE) => X q.1 q.2) := by
    unfold X
    fun_prop
  have hnorm' (k : ℕ) (q : ℝ × (GaussianE × GaussianE))
      (h : q ∈ closedBall (0:ℝ) d ×ˢ K) : ‖X q.1 q.2‖^k ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hn q.1 h.1 q.2 h.2))
  have huC : Continuous (fun q : ℝ × (GaussianE × GaussianE) => ⟪X q.1 q.2,u⟫) :=
    hC.inner continuous_const
  have hvC : Continuous (fun q : ℝ × (GaussianE × GaussianE) => ⟪X q.1 q.2,v⟫) :=
    hC.inner continuous_const
  have hF : ContinuousOn (fun q : ℝ × (GaussianE × GaussianE) => dipoleCoulombFirst (X q.1 q.2) u)
      (closedBall (0:ℝ) d ×ˢ K) := by
    unfold dipoleCoulombFirst
    exact huC.neg.continuousOn.div (hC.norm.pow 3).continuousOn (hnorm' 3)
  have hF' : ContinuousOn (fun q : ℝ × (GaussianE × GaussianE) => gaussPhysicalDipole (X q.1 q.2) u v)
      (closedBall (0:ℝ) d ×ˢ K) := by
    unfold gaussPhysicalDipole
    exact (((continuous_const.mul huC).mul hvC).continuousOn.div (hC.norm.pow 5).continuousOn (hnorm' 5)).sub
      (continuous_const.continuousOn.div (hC.norm.pow 3).continuousOn (hnorm' 3))
  have hD (s : ℝ) (hs : s ∈ ball (0:ℝ) d) (p : GaussianE × GaussianE) (hp : p ∈ K) :
      HasDerivAt (fun t : ℝ => dipoleCoulombFirst (X t p) u) (gaussPhysicalDipole (X s p) u v) s := by
    have he (t : ℝ) : X t p = ((x-p.1)-p.2)+t • v := by
      unfold X
      abel
    have h := dipoleCoulombSecond_line (X s p) u v (hn s (ball_subset_closedBall hs) p hp)
    rw [he s] at h
    simp_rw [he]
    exact dipole_translate_line_hasDerivAt (fun q => dipoleCoulombFirst q u) ((x-p.1)-p.2) v s _ h
  have h := dipole_localCompact_derivative μ K hK hKm hμ (fun t p => dipoleCoulombFirst (X t p) u)
    (fun t p => gaussPhysicalDipole (X t p) u v) 0 d hd hF hF' hD
  simpa only [dipoleCenteredFirst, K, μ, X, zero_smul, add_zero] using h
#print axioms dipoleCentered_second_line
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology

theorem dipoleCenteredScalar_eq (r : ℝ) (x : GaussianE) (hr : 0<r) (hx : 2*r<‖x‖) :
    dipoleCenteredScalar r x = doubleBallPotential r x := by
  let ν : Measure GaussianE := volume
  let B := closedBall (0:GaussianE) r
  let A := ball (0:GaussianE) r
  have hAe : A =ᵐ[ν] B := ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball ν 0 r).le measurableSet_ball.nullMeasurableSet
    measure_closedBall_lt_top.ne
  have hEq : ν.restrict A = ν.restrict B := Measure.restrict_congr_set hAe
  have hcont : ContinuousOn (fun p : GaussianE × GaussianE => ‖(x-p.1)-p.2‖⁻¹) (B ×ˢ B) := by
    have hc : Continuous (fun p : GaussianE × GaussianE => ‖(x-p.1)-p.2‖) := by fun_prop
    exact hc.continuousOn.inv₀ (fun p hp => norm_ne_zero_iff.mpr (dipole_center_pair_ne x r hx p hp))
  have hi : Integrable (fun p : GaussianE × GaussianE => ‖(x-p.1)-p.2‖⁻¹)
      ((ν.restrict B).prod (ν.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hcont.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  change (∫ p, ‖(x-p.1)-p.2‖⁻¹ ∂((ν.prod ν).restrict (B ×ˢ B))) =
    ∫ y, ∫ z, ‖(x-y)-z‖⁻¹ ∂ν.restrict A ∂ν.restrict A
  rw [hEq, ← Measure.prod_restrict]
  exact integral_prod _ hi

theorem dipoleCentered_hessian_average (r : ℝ) (x u v : GaussianE) (hr : 0<r)
    (hx : 2*r<‖x‖) :
    (∫ p in closedBall (0:GaussianE) r ×ˢ closedBall (0:GaussianE) r,
      gaussPhysicalDipole ((x-p.1)-p.2) u v ∂(volume.prod volume)) =
    (volume.real (closedBall (0:GaussianE) r))^2*gaussPhysicalDipole x u v := by
  have hD (y : GaussianE) (hy : 2*r<‖y‖) :
      deriv (fun s : ℝ => doubleBallPotential r (y+s • u)) 0 =
        dipoleCenteredFirst r y u := by
    have hC : Continuous (fun s : ℝ => ‖y+s • u‖) := by fun_prop
    have hn : ∀ᶠ s : ℝ in 𝓝 0, 2*r<‖y+s • u‖ :=
      (isOpen_lt continuous_const hC).mem_nhds (by simpa using hy)
    have he : (fun s : ℝ => doubleBallPotential r (y+s • u)) =ᶠ[𝓝 0]
        (fun s => dipoleCenteredScalar r (y+s • u)) :=
      hn.mono (fun s hs => (dipoleCenteredScalar_eq r _ hr hs).symm)
    rw [he.deriv_eq]
    exact (dipoleCentered_line r y u hy).deriv
  have hC : Continuous (fun t : ℝ => ‖x+t • v‖) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 2*r<‖x+t • v‖ :=
    (isOpen_lt continuous_const hC).mem_nhds (by simpa using hx)
  have he : (fun t : ℝ => deriv (fun s : ℝ => doubleBallPotential r ((x+t • v)+s • u)) 0)
      =ᶠ[𝓝 0] (fun t => dipoleCenteredFirst r (x+t • v) u) :=
    hn.mono (fun t ht => hD _ ht)
  have h := uniformBall_double_hessian x u v r hr hx
  rw [he.deriv_eq,(dipoleCentered_second_line r x u v hx).deriv] at h
  simpa only [gaussPhysicalDipole, real_inner_comm u v, measureReal_def,
    Measure.addHaar_closedBall_eq_addHaar_ball] using h
#print axioms dipoleCentered_hessian_average
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem dipole_setIntegral_reflect_shift (c : GaussianE) (r : ℝ) (f : GaussianE → ℝ) :
    (∫ x in closedBall c r, f x) = ∫ y in closedBall (0:GaussianE) r, f (c-y) := by
  let e : GaussianE ≃ᵐ GaussianE := (MeasurableEquiv.neg GaussianE).trans (MeasurableEquiv.addRight c)
  have he (y : GaussianE) : e y = c-y := by change -y+c = _; abel
  have hm : Measure.map e (volume : Measure GaussianE) = volume := by
    change Measure.map ((fun y : GaussianE => y+c) ∘ (fun y : GaussianE => -y)) volume = volume
    have hneg : Measure.map (fun y : GaussianE => -y) (volume : Measure GaussianE) = volume :=
      (LinearIsometryEquiv.neg ℝ : GaussianE ≃ₗᵢ[ℝ] GaussianE).measurePreserving.map_eq
    rw [← Measure.map_map (by fun_prop : Measurable (fun y : GaussianE => y+c))
      (by fun_prop : Measurable (fun y : GaussianE => -y)),
      hneg, map_add_right_eq_self]
  have hp : e ⁻¹' closedBall c r = closedBall 0 r := by
    ext x
    simp only [mem_preimage, he, mem_closedBall, _root_.dist_eq_norm, sub_zero]
    rw [show c-x-c = -x by abel, _root_.norm_neg]
  simpa only [hm, hp, he] using setIntegral_map_equiv (μ := (volume : Measure GaussianE)) e f (closedBall c r)

theorem dipole_setIntegral_shift (c : GaussianE) (r : ℝ) (f : GaussianE → ℝ) :
    (∫ x in closedBall c r, f x) = ∫ y in closedBall (0:GaussianE) r, f (c+y) := by
  let e : GaussianE ≃ᵐ GaussianE := MeasurableEquiv.addRight c
  have he (y : GaussianE) : e y = c+y := by change y+c = _; abel
  have hm : Measure.map e (volume : Measure GaussianE) = volume := map_add_right_eq_self _ _
  have hp : e ⁻¹' closedBall c r = closedBall 0 r := by
    ext x
    simp only [mem_preimage, he, mem_closedBall, _root_.dist_eq_norm, sub_zero]
    rw [show c+x-c = x by abel]
  simpa only [hm, hp, he] using setIntegral_map_equiv (μ := (volume : Measure GaussianE)) e f (closedBall c r)

theorem dipole_hessian_closedBalls_center (c d u v : GaussianE) (r : ℝ) (hr : 0<r)
    (hsep : 2*r<‖c-d‖) :
    (∫ p in closedBall c r ×ˢ closedBall d r,
      gaussPhysicalDipole (p.1-p.2) u v ∂(volume.prod volume)) =
      (volume.real (closedBall (0:GaussianE) r))^2*gaussPhysicalDipole (c-d) u v := by
  let μ := (volume : Measure GaussianE)
  let B := closedBall (0:GaussianE) r
  let f (x y : GaussianE) := gaussPhysicalDipole (x-y) u v
  let g (x y : GaussianE) := gaussPhysicalDipole (((c-d)-x)-y) u v
  have hi : Integrable (fun p : GaussianE × GaussianE => f p.1 p.2)
      ((μ.restrict (closedBall c r)).prod (μ.restrict (closedBall d r))) := by
    rw [Measure.prod_restrict]
    refine (show ContinuousOn (fun p : GaussianE × GaussianE => f p.1 p.2) _ from ?_).integrableOn_compact
      ((isCompact_closedBall c r).prod (isCompact_closedBall d r))
    have hz (p : GaussianE × GaussianE) (hp : p ∈ closedBall c r ×ˢ closedBall d r) : p.1-p.2 ≠ 0 := by
      have h := (gauss_closedBalls_delta c d r p.1 p.2 hp.1 hp.2).1
      intro h0
      rw [h0, _root_.norm_zero] at h
      linarith
    have hC : Continuous (fun p : GaussianE × GaussianE => p.1-p.2) := by fun_prop
    unfold f gaussPhysicalDipole
    exact (((continuous_const.mul (hC.inner continuous_const)).mul (hC.inner continuous_const)).continuousOn.div
      (hC.norm.pow 5).continuousOn (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz p hp)))).sub
      (continuous_const.continuousOn.div (hC.norm.pow 3).continuousOn
        (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz p hp))))
  have hj : Integrable (fun p : GaussianE × GaussianE => g p.1 p.2)
      ((μ.restrict B).prod (μ.restrict B)) := by
    rw [Measure.prod_restrict]
    refine (show ContinuousOn (fun p : GaussianE × GaussianE => g p.1 p.2) _ from ?_).integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hC : Continuous (fun p : GaussianE × GaussianE => ((c-d)-p.1)-p.2) := by fun_prop
    have hz (p : GaussianE × GaussianE) (hp : p ∈ B ×ˢ B) : ((c-d)-p.1)-p.2 ≠ 0 :=
      dipole_center_pair_ne (c-d) r hsep p hp
    unfold g gaussPhysicalDipole
    exact (((continuous_const.mul (hC.inner continuous_const)).mul (hC.inner continuous_const)).continuousOn.div
      (hC.norm.pow 5).continuousOn (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz p hp)))).sub
      (continuous_const.continuousOn.div (hC.norm.pow 3).continuousOn
        (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz p hp))))
  change (∫ p, f p.1 p.2 ∂((μ.prod μ).restrict (closedBall c r ×ˢ closedBall d r))) = _
  rw [← Measure.prod_restrict, integral_prod _ hi]
  change (∫ (x : GaussianE) in closedBall c r, ∫ (y : GaussianE) in closedBall d r, f x y) = _
  rw [dipole_setIntegral_reflect_shift c r (fun x => ∫ (y : GaussianE) in closedBall d r, f x y)]
  have hinner (x : GaussianE) :
      (∫ y in closedBall d r, f (c-x) y) = ∫ y in closedBall 0 r, f (c-x) (d+y) :=
    dipole_setIntegral_shift d r (f (c-x))
  simp_rw [hinner]
  have hfg (x y : GaussianE) : f (c-x) (d+y) = g x y := by
    unfold f g
    congr 1
    abel
  simp_rw [hfg]
  rw [← integral_prod _ hj, Measure.prod_restrict]
  exact dipoleCentered_hessian_average r (c-d) u v hr hsep
#print axioms dipole_hessian_closedBalls_center
end SignedTFIM
