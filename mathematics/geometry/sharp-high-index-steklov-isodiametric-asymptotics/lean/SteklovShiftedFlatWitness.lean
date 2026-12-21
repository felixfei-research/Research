import SteklovStripNegativeCount
import SteklovPhysicalCellForm
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
The exact mixed-Dirichlet trial subspace translated to a real coordinate
window, retaining its true bulk energy, side mass, scalar count and
vanishing at both artificial cuts.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

def translatedStripTrial (l : ℝ) : PlanarTest →ₗ[ℝ] PlanarTest where
  toFun u x y := u (x-l) y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translatedStripTrial_injective (l : ℝ) :
    Function.Injective (translatedStripTrial l) := by
  intro u v h
  funext x y
  have hh := congrFun (congrFun h (x+l)) y
  change u (x+l-l) y = v (x+l-l) y at hh
  simpa using hh

theorem translatedStripTrial_smooth (l : ℝ) (u : PlanarTest)
    (hu : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2)) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => translatedStripTrial l u p.1 p.2) :=
  hu.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

theorem translatedStrip_bulk (l r h : ℝ) (u : PlanarTest) :
    flatCellBulk l r h (translatedStripTrial l u) = stripEnergyPair (r-l) h u u := by
  have hD (x y : ℝ) : probeEnergyDensity (translatedStripTrial l u) x y =
      probeEnergyDensity u (x-l) y := by
    unfold probeEnergyDensity
    change (deriv (fun v => u (v-l) y) x)^2+(deriv (u (x-l)) y)^2 = _
    rw [deriv_comp_sub_const (fun z : ℝ => u z y) l x]
  calc
    _ = ∫ x in l..r, ∫ y in -h..h, probeEnergyDensity u (x-l) y := by
      unfold flatCellBulk flatCellVerticalEnergy
      apply intervalIntegral.integral_congr
      intro x _
      simp only [hD]
    _ = ∫ x in l-l..r-l, ∫ y in -h..h, probeEnergyDensity u x y :=
      intervalIntegral.integral_comp_sub_right (fun x => ∫ y in -h..h, probeEnergyDensity u x y) l
    _ = _ := by simp only [sub_self,stripEnergyPair,probeEnergyDensity,pow_two]

theorem translatedStrip_trace {l r h : ℝ} (hlr : l ≤ r) (u : PlanarTest)
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2)) :
    flatCellBoundaryTrace l r h (translatedStripTrial l u) = stripTracePair (r-l) h u u := by
  have hs (y : ℝ) : (∫ x in Icc l r, (translatedStripTrial l u x y)^2) =
      ∫ x in (0 : ℝ)..r-l, (u x y)^2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
    change (∫ x in l..r, (u (x-l) y)^2) = _
    simpa only [sub_self] using
      (intervalIntegral.integral_comp_sub_right (a := l) (b := r) (fun x => (u x y)^2) l)
  have hC (y : ℝ) : Continuous (fun x : ℝ => (u x y)^2) :=
    (hu.comp (continuous_id.prodMk continuous_const)).pow 2
  unfold flatCellBoundaryTrace stripTracePair
  rw [hs,hs,← intervalIntegral.integral_add ((hC h).intervalIntegrable _ _)
    ((hC (-h)).intervalIntegrable _ _)]
  simp only [pow_two]

theorem actual_shifted_rectangular_D_count {l r h t : ℝ}
    (hlr : l < r) (hh : 0 < h) (ht : 0 < t) :
    ∃ W : Submodule ℝ PlanarTest, FiniteDimensional ℝ W ∧
      ((r-l)*t/Real.pi*stripCountProfile (t*h)-2 ≤ (Module.finrank ℝ W : ℝ)) ∧
      (∀ u ∈ W, ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
        ∀ y, u l y = 0 ∧ u r y = 0) ∧
      (∀ u ∈ W, u ≠ 0 → flatCellBulk l r h u-t*flatCellBoundaryTrace l r h u < 0) ∧
      detectsTwoTraces l r h W := by
  obtain ⟨S,_,hD,hSmooth,hN,hT⟩ := actual_rectangular_D_strip_count (sub_pos.mpr hlr) hh ht
  by_cases hZero : Module.finrank ℝ S = 0
  · have hD₀ : (r-l)*t/Real.pi*stripCountProfile (t*h)-2 ≤ 0 := by simpa [hZero] using hD
    refine ⟨⊥,inferInstance,?_,?_,?_,?_⟩
    · simpa [finrank_bot] using hD₀
    · rintro u hu
      have e : u = 0 := (Submodule.mem_bot (R := ℝ)).1 hu
      subst u
      exact ⟨contDiff_const,fun _ => ⟨rfl,rfl⟩⟩
    · intro u hu hN'
      exact (hN' ((Submodule.mem_bot (R := ℝ)).1 hu)).elim
    · intro u hu hN'
      exact (hN' ((Submodule.mem_bot (R := ℝ)).1 hu)).elim
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero hZero)
  let F := (translatedStripTrial l).comp S.subtype
  have hFi : Function.Injective F := (translatedStripTrial_injective l).comp Subtype.val_injective
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_⟩
  · rwa [LinearMap.finrank_range_of_inj hFi]
  · rintro u ⟨v,rfl⟩
    obtain ⟨hSm,hEnd⟩ := hSmooth v v.property
    refine ⟨translatedStripTrial_smooth l v hSm,fun y => ?_⟩
    change (v : PlanarTest) (l-l) y = 0 ∧ (v : PlanarTest) (r-l) y = 0
    simpa only [sub_self] using hEnd y
  · rintro u ⟨v,rfl⟩ hv
    have hv0 : (v : PlanarTest) ≠ 0 := by
      intro e
      exact hv (by rw [show v=0 from Subtype.ext e,map_zero])
    have hV := hN v v.property hv0
    change flatCellBulk l r h (translatedStripTrial l v) -
      t*flatCellBoundaryTrace l r h (translatedStripTrial l v) < 0
    rw [translatedStrip_bulk,translatedStrip_trace hlr.le _ (hSmooth v v.property).1.continuous]
    exact hV
  · rintro u ⟨v,rfl⟩ hv
    have hv0 : (v : PlanarTest) ≠ 0 := by
      intro e
      exact hv (by rw [show v=0 from Subtype.ext e,map_zero])
    obtain ⟨x,hx,hS⟩ := hT v v.property hv0
    have hI : l+x ∈ Icc l r := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨l+x,hI,?_⟩
    change (v : PlanarTest) (l+x-l) h ≠ 0 ∨ (v : PlanarTest) (l+x-l) (-h) ≠ 0
    simpa only [add_comm l x,add_sub_cancel_right] using hS

#print axioms actual_shifted_rectangular_D_count

end SharpSteklov
