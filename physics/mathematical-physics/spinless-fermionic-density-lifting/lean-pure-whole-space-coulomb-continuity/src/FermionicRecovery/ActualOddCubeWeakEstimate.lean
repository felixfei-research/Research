import FermionicRecovery.RelativeCoordinateFiberChart
import FermionicRecovery.OddCubeIntegral

/-!
# Odd relative-cube mass charged to actual local weak derivatives
The local reflection bound is transported back to the same physical
relative tensor cube using exact restricted product volume. Its finite
charge is assembled for genuine weak-coordinate data. This eliminates a
supplied reflection comparison in the preceding purely finite assembly.
-/
open MeasureTheory Filter Set Function
open scoped BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1150000

variable {d n : ℕ}

noncomputable def relativeTensorVolume (d n : ℕ) : Measure (RelativeTensor d n) :=
  (volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ))

theorem actual_weak_relative_single_reflection_on_cube
    (i : Fin (d+1)) (u q : RelativeTensor d n → ℝ)
    (hu : Measurable u) (hq : Measurable q)
    (hu₂ : Integrable (fun z => u z^2) (relativeTensorVolume d n))
    (hq₂ : Integrable (fun z => q z^2) (relativeTensorVolume d n))
    (hW : IsWeakDirectionalDerivative (μ := relativeTensorVolume d n) (Pi.single i (1:ℝ),0) u q)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ z in relativeTensorCube s, (u z-u (oneRelativeReflection i z))^2
      ∂relativeTensorVolume d n) ≤
      4*s^2 * ∫ z in relativeTensorCube s, q z^2 ∂relativeTensorVolume d n := by
  let T := relativeCoordinateFiberChart d n i
  let ν := AxisTensorVol (RelativeTransverse d n)
  let μ := relativeTensorVolume d n
  let A := actualRelativeTransverseBox d n s
  let B := Icc (-s) s ×ˢ A
  let R := relativeTensorCube (m := d+1) (Y := PhysicalAxis d n → ℝ) s
  let f := u ∘ T.symm
  let a := q ∘ T.symm
  have hT : MeasurePreserving T μ ν := relativeCoordinateFiber_preserving d n i
  have hInv := hT.symm T
  have hB : MeasurableSet B := measurableSet_Icc.prod (actualRelativeTransverseBox_measurable d n s)
  have hR : T ⁻¹' B = R := actualRelativeBox_preimage d n i s
  have hTR : MeasurePreserving T (μ.restrict R) (ν.restrict B) := by
    simpa only [hR] using hT.restrict_preimage hB
  have hf₂ : Integrable (fun t => f t^2) ν := hInv.integrable_comp_of_integrable hu₂
  have ha₂ : Integrable (fun t => a t^2) ν := hInv.integrable_comp_of_integrable hq₂
  have hPair : IsFirstAxisWeakDerivative f a := actualRelativeWeak_firstFiber d n i u q hW
  have hRect := actual_local_reflection_on_rectangle f a (hu.comp T.symm.measurable)
    (hq.comp T.symm.measurable) hf₂ ha₂ hPair hs A
  have hSwap (z : RelativeTensor d n) :
      T.symm (-(T z).1,(T z).2) = oneRelativeReflection i z := by
    apply T.injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact (actualRelativeReflection_fiber d n i z).symm
  have hL := hTR.integral_comp' (fun t : ℝ × (RelativeTransverse d n → ℝ) => (f t-f (-t.1,t.2))^2)
  have hQ := hTR.integral_comp' (fun t : ℝ × (RelativeTransverse d n → ℝ) => a t^2)
  change (∫ z, (u z-u (oneRelativeReflection i z))^2 ∂μ.restrict R) ≤
    4*s^2 * ∫ z, (q z)^2 ∂μ.restrict R
  convert hRect using 1
  · simpa only [Function.comp_apply, f,MeasurableEquiv.symm_apply_apply,hSwap] using hL
  · congr 1
    simpa only [Function.comp_apply,a,MeasurableEquiv.symm_apply_apply] using hQ

theorem actual_odd_relative_tensor_cube_mass
    (u : RelativeTensor d n → ℝ) (q : Fin (d+1) → RelativeTensor d n → ℝ)
    (hu : Measurable u) (hU₂ : Integrable (fun z => u z^2) (relativeTensorVolume d n))
    (hq : ∀ i, Measurable (q i)) (hQ₂ : ∀ i, Integrable (fun z => (q i z)^2) (relativeTensorVolume d n))
    (hW : ∀ i, IsWeakDirectionalDerivative (μ := relativeTensorVolume d n) (Pi.single i (1:ℝ),0) u (q i))
    (hOdd : ∀ᵐ z ∂relativeTensorVolume d n, u ((fun j => -z.1 j),z.2) = -u z)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ z in relativeTensorCube s, u z^2 ∂relativeTensorVolume d n) ≤
      ((d+1:ℕ):ℝ)*s^2*
        ∑ i ∈ Finset.range (d+1),
          if h : i < d+1 then ∫ z in relativeTensorCube s, (q ⟨i,h⟩ z)^2 ∂relativeTensorVolume d n
          else 0 := by
  let E (i : ℕ) := if h : i < d+1 then
    ∫ z in relativeTensorCube s, (q ⟨i,h⟩ z)^2 ∂relativeTensorVolume d n else 0
  apply odd_cube_mass_from_coordinate_comparisons (volume : Measure (PhysicalAxis d n → ℝ))
    s u hu hU₂ hOdd E
  intro i hi
  have hRef := actual_weak_relative_single_reflection_on_cube ⟨i,hi⟩
    u (q ⟨i,hi⟩) hu (hq _) hU₂ (hQ₂ _) (hW _) hs
  have hDiff (z : RelativeTensor d n) :
      (u (oneRelativeReflection ⟨i,hi⟩ z)-u z)^2 = (u z-u (oneRelativeReflection ⟨i,hi⟩ z))^2 := by ring
  simpa only [E,dif_pos hi,hDiff] using hRef

end FermionicRecovery
