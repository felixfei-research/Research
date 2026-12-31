import CDPlaneTwoPieces
import OpenBallAllPre24
import ThreeQubitAllCut24

open Filter Set
open scoped Topology BigOperators ComplexOrder
noncomputable section
namespace ChenDokovic

theorem qArc_offCenter_good (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) (hc : u≠qCrossCenter24) :
    ∀ᶠ t in 𝓝 (0:ℝ), |cdArcA24 u|<1 ∧ |cdArcB24 u+t|<1 := by
  have hApos (t : ℝ) (ht : 0≤t) : 0≤cdArcA24 t := by unfold cdArcA24; positivity
  have hAne : (cdArcA24 u)^2 ≠ 1/2 := by
    rw [←qCrossCenter_sq24]
    intro h
    have hEq : cdArcA24 u = cdArcA24 qCrossCenter24 :=
      (sq_eq_sq₀ (hApos u hu.1.le) (hApos _ qCrossCenter_interval24.1.le)).mp h
    exact hc ((StrictMonoOn.injOn qCrossCenter_strictMonoA24) ⟨hu.1.le,hu.2.le⟩
      ⟨qCrossCenter_interval24.1.le,qCrossCenter_interval24.2.le⟩ hEq)
  have ha : |cdArcA24 u|<1 := by
    rw [abs_of_nonneg (hApos u hu.1.le)]
    exact (sq_lt_sq₀ (hApos u hu.1.le) zero_le_one).1 (by simpa using cdArcA24_sq_lt_one u hu.1 hu.2)
  have hb : |cdArcB24 u|<1 := by
    rw [abs_of_pos (cdArcB24_pos u hu.1 hu.2)]
    exact cdArcB24_lt_one_of_off_center u hu.1 hu.2 hAne
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |cdArcB24 u+t|<1 := by
    have hc : Continuous (fun t : ℝ => |cdArcB24 u+t|) := (continuous_const.add continuous_id).abs
    exact hc.continuousAt.eventually_lt (g := fun _ : ℝ => (1:ℝ)) continuousAt_const (by simpa using hb)
  exact hn.mono fun _ h=>⟨ha,h⟩

theorem qPlane_actual_quantified_arc {I : Type*} [Fintype I]
    (p : I → MvPolynomial (Fin 2) ℝ)
    (hT : ∀ a b, |a|<1 → |b|<1 →
      qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) →
      ∀ j,0≤MvPolynomial.eval ![a,b] (p j)) :
    ∃ E : Finset ℝ, E.card ≤ 4*∑ i,(p i).totalDegree ∧
      ∀ u∈Ioo qCrossCenter24 1, u∉E →
        ∃ d>0, ∀ t∈Ioo (0:ℝ) d,
          let M := qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)
          M.trace=1 ∧ M.PosDef ∧ (∀ S : Finset (Fin 3), (qPartialTranspose24 S M).PosDef) ∧
          (∀ σ : Equiv.Perm (Fin 3), qFixedCutCone σ M) ∧
          M∉multiSeparableCone24 (fun _ : Fin 3=>Bool) ∧
          ∀ j,0≤MvPolynomial.eval ![cdArcA24 u,cdArcB24 u+t] (p j) := by
  classical
  refine ⟨actualArcExceptional p,actualArcExceptional_card p,?_⟩
  intro u hu hE
  have hL (v : ℝ) (hv : v∈Ioo (0:ℝ) qCrossCenter24) :
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ j,0≤actualArcTest (p j) v t := by
    filter_upwards [qArc_offCenter_good v ⟨hv.1,hv.2.trans qCrossCenter_interval24.2⟩ hv.2.ne,
      qCrossCenter_left24 v hv] with t ht htSep j
    rw [qPlane_arc_test_eval]
    exact hT _ _ ht.1 ht.2 htSep j
  have hgood := qArc_offCenter_good u ⟨qCrossCenter_interval24.1.trans hu.1,hu.2⟩ hu.1.ne'
  have hcross := qCrossCenter_right24 u hu
  have hR : ∀ᶠ t in 𝓝 (0:ℝ), t<0 → ∀ j,0≤actualArcTest (p j) u t := by
    filter_upwards [hgood,hcross] with t ht hc hneg j
    rw [qPlane_arc_test_eval]
    exact hT _ _ ht.1 ht.2 ((hc hneg.ne).mpr hneg) j
  have hPass := actualArc_outward p 0 qCrossCenter24 qCrossCenter_interval24.1 hL u hE hR
  have hAll : ∀ᶠ t in 𝓝 (0:ℝ), 0<t →
      let M := qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)
      M.trace=1 ∧ M.PosDef ∧ (∀ S : Finset (Fin 3), (qPartialTranspose24 S M).PosDef) ∧
      (∀ σ : Equiv.Perm (Fin 3), qFixedCutCone σ M) ∧
      M∉multiSeparableCone24 (fun _ : Fin 3=>Bool) ∧
      ∀ j,0≤MvPolynomial.eval ![cdArcA24 u,cdArcB24 u+t] (p j) := by
    filter_upwards [hgood,hcross,hPass] with t ht hc hp htp
    have hpp := qPlaneState24_strictPPT _ _ ht.1 ht.2
    refine ⟨qXState24_trace _,hpp.1,hpp.2,?_,?_,?_⟩
    · apply qXState_all_fixed_cuts24
      intro j
      fin_cases j
      · exact ht.1.le
      · exact ht.1.le
      · exact ht.2.le
      · norm_num
    · exact fun H=>not_lt_of_ge htp.le ((hc htp.ne').mp H)
    · intro j
      rw [←qPlane_arc_test_eval]
      exact hp htp j
  obtain ⟨d,hd,hD⟩ := Metric.eventually_nhds_iff.mp hAll
  refine ⟨d,hd,?_⟩
  intro t ht
  apply hD ?_ ht.1
  simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2

#print axioms qPlane_actual_quantified_arc
end ChenDokovic
