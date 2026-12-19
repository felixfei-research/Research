import IntrinsicCriticalPhysicalLeg

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg SmoothLift turn)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt smooth_parameter_inverse_extension)

abbrev LegTimes (p : BaseLeg) := Icc 0 p.duration

structure ClosedPeriodicLeg (p : BaseLeg) where
  value : ℝ×ℝ→ℝ
  smooth : ContDiff ℝ ∞ value
  periodic : ∀ t∈LegTimes p, Periodic (fun x => value (t,x)) turn

def ClosedPeriodicLeg.dx {p : BaseLeg} (P : ClosedPeriodicLeg p) : ClosedPeriodicLeg p where
  value := spacePartial P.value
  smooth := spacePartial_smooth P.smooth
  periodic := fun t ht x => by
    have H := (spacePartial_hasDerivAt P.smooth t (x+turn)).comp x
      ((hasDerivAt_id x).add_const turn)
    have hM : (fun y : ℝ => P.value (t,y+turn))=(fun y => P.value (t,y)) :=
      funext (P.periodic t ht)
    have H' := hM ▸ (show HasDerivAt (fun y : ℝ => P.value (t,y+turn))
      (spacePartial P.value (t,x+turn)) x by simpa using H)
    exact H'.unique (spacePartial_hasDerivAt P.smooth t x)

theorem ClosedPeriodicLeg.profiles_exists {p : BaseLeg} (P : ClosedPeriodicLeg p) :
    ∃ g : LegTimes p→PeriodicProfile, Continuous g ∧
      ∀ t (x : ℝ), g t x=(P.value (t,x):ℂ) := by
  have hc : Continuous (fun z : LegTimes p × ℝ => (P.value (z.1,z.2):ℂ)) :=
    Complex.continuous_ofReal.comp
      (P.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  exact periodic_profile_continuousMap hc (fun s x => congrArg Complex.ofReal (P.periodic s s.property x))

def ClosedPeriodicLeg.circ {p : BaseLeg} (P : ClosedPeriodicLeg p) : LegTimes p→PeriodicProfile :=
  P.profiles_exists.choose

theorem ClosedPeriodicLeg.circ_cont {p : BaseLeg} (P : ClosedPeriodicLeg p) :
    Continuous P.circ := P.profiles_exists.choose_spec.1

theorem ClosedPeriodicLeg.circ_eval {p : BaseLeg} (P : ClosedPeriodicLeg p)
    (s : LegTimes p) (x : ℝ) :
    P.circ s x=(P.value (s,x):ℂ) :=
  P.profiles_exists.choose_spec.2 s x

theorem ClosedPeriodicLeg.circ_dx {p : BaseLeg} (P : ClosedPeriodicLeg p) (s : LegTimes p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => P.circ s y) (P.dx.circ s x) x := by
  simp_rw [P.circ_eval,P.dx.circ_eval]
  exact (spacePartial_hasDerivAt P.smooth s x).ofReal_comp

theorem closed_original_profiles (p : BaseLeg) (S : p.JointSmooth) :
    ∃ B U : ClosedPeriodicLeg p,
      (∀ t∈LegTimes p, ∀ x, B.value (t,x) = (p.lift t).ell ((p.lift t).inv x)) ∧
      (∀ t∈Ioo 0 p.duration, ∀ x, (U.value (t,x):ℂ)=p.euler t x) := by
  obtain ⟨Φ,hΦ,hΦeq⟩ := S.liftExt
  obtain ⟨J,hJ,hJeq⟩ := S.logExt
  let oldInv := fun q : ℝ×ℝ => (p.lift q.1).inv q.2
  have hDiff (s : ℝ) (hs : s∈LegTimes p) (x : ℝ) :
      spacePartial Φ (s,x)=deriv (p.lift s).f x := by
    have h := spacePartial_hasDerivAt hΦ s x
    have he : (fun z : ℝ => Φ (s,z)) = (p.lift s).f :=
      funext fun z => hΦeq (x := (s,z)) ⟨hs,mem_univ _⟩
    rw [he] at h
    exact h.deriv.symm
  obtain ⟨Ψ,hΨ,hΨeq⟩ := smooth_parameter_inverse_extension isClosed_Icc
    (nonempty_Icc.mpr p.duration_pos.le) hΦ
    (B := oldInv) (fun s hs x => by
      change (p.lift s).inv (Φ (s,x))=x
      rw [hΦeq (x := (s,x)) ⟨hs,mem_univ _⟩,(p.lift s).leftInv])
    (fun s hs x => by
      change Φ (s,(p.lift s).inv x)=x
      rw [hΦeq (x := (s,(p.lift s).inv x)) ⟨hs,mem_univ _⟩]
      exact (p.lift s).rightInv x)
    (fun s hs x => by rw [hDiff s hs x]; exact ((p.lift s).jacPos _).ne')
  let R : ℝ×ℝ→ℝ×ℝ := fun q => (q.1,Ψ q)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk hΨ
  have hBper : ∀ t∈LegTimes p, Periodic (fun x => (J ∘ R) (t,x)) turn := by
    intro s hs x
    change J (s,Ψ (s,x+turn)) = J (s,Ψ (s,x))
    rw [hΨeq s hs,hΨeq s hs]
    dsimp [oldInv]
    rw [SmoothLift.inv_turn]
    rw [hJeq (x := (s,(p.lift s).inv x+turn)) ⟨hs,mem_univ _⟩,
      hJeq (x := (s,(p.lift s).inv x)) ⟨hs,mem_univ _⟩]
    exact (p.lift s).ell_periodic _
  let B : ClosedPeriodicLeg p := ⟨J ∘ R,hJ.comp hR,hBper⟩
  have Tperiod (s : ℝ) (hs : s∈LegTimes p) :
      Periodic (fun x => timePartial Φ (s,x)) turn := by
    intro x
    have H := (timePartial_hasDerivAt hΦ s (x+turn)).hasDerivWithinAt (s := LegTimes p)
    have K := ((timePartial_hasDerivAt hΦ s x).add_const turn).hasDerivWithinAt (s := LegTimes p)
    have same (v : ℝ) (hv : v∈LegTimes p) : Φ (v,x+turn)=Φ (v,x)+turn := by
      rw [hΦeq (x := (v,x+turn)) ⟨hv,mem_univ _⟩,hΦeq (x := (v,x)) ⟨hv,mem_univ _⟩]
      exact (p.lift v).equivariant x
    have hh := H.congr (fun v hv => (same v hv).symm) (same s hs).symm
    have hd := uniqueDiffOn_Icc p.duration_pos s hs
    exact (hh.derivWithin hd).symm.trans (K.derivWithin hd)
  have hUper : ∀ t∈LegTimes p, Periodic (fun x => (timePartial Φ ∘ R) (t,x)) turn := by
    intro s hs x
    change timePartial Φ (s,Ψ (s,x+turn)) = timePartial Φ (s,Ψ (s,x))
    rw [hΨeq s hs,hΨeq s hs]
    dsimp [oldInv]
    rw [SmoothLift.inv_turn]
    exact Tperiod s hs _
  let U : ClosedPeriodicLeg p := ⟨timePartial Φ ∘ R,(timePartial_smooth hΦ).comp hR,hUper⟩
  refine ⟨B,U,?_,?_⟩
  · intro t ht x
    change J (t,Ψ (t,x)) = _
    rw [hΨeq t ht]
    exact hJeq (x := (t,(p.lift t).inv x)) ⟨ht,mem_univ _⟩
  · intro t ht x
    change (timePartial Φ (t,Ψ (t,x)):ℂ)=(p.phiT t ((p.lift t).inv x):ℂ)
    rw [hΨeq t (Ioo_subset_Icc_self ht)]
    congr 1
    have H := timePartial_hasDerivAt hΦ t ((p.lift t).inv x)
    have HE : (fun s : ℝ => (p.lift s).f ((p.lift t).inv x)) =ᶠ[𝓝 t]
        (fun s => Φ (s,(p.lift t).inv x)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hΦeq (x := (s,(p.lift t).inv x)) ⟨Ioo_subset_Icc_self hs,mem_univ _⟩).symm
    exact (H.congr_of_eventuallyEq HE).unique (p.phiT_exact t ht _)

#print axioms closed_original_profiles
end VirasoroCritical
