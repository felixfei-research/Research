import GibbsThermalLaw
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ
theorem actual_stationary_cylinder_neighborhood_escape
    (Aminus : A) (r : Fin (k+1)) (hr : 0<r.val) (R : ℕ) (hR : R<r.val)
    (W : Submodule ℝ A) (hAm : Aminus ∈ W) (hW : ∀ w : W, ShortBlock R w.val)
    (a M : ℝ) (ha : 0<a) (hM : 0<M) :
    ∃ (d : ℕ) (p : Block (k+d)→ℝ) (hp : Flow (@src (k+d)) (@dst (k+d)) p)
      (F : Ultrafilter ℕ) (ε : ℝ), (F:Filter ℕ)≤atTop ∧ 0<ε ∧ (∀ e,0<p e) ∧
      Tendsto (fun n => profileSeq (Aminus+a • bond r) n d) (F:Filter ℕ) (nhds p) ∧
      let L := liftBlockLM (show k≤k+d by omega)
      let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
      let V := W.map L ⊔ Submodule.span ℝ {bond b+(16*M/a) • wholeWordPenalty}
      let base := L Aminus+a • bond b
      (∃ (ν : Measure Configuration), IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
        ‖cylinderMass ν-p‖<ε) ∧
      ∀ (ν : Measure Configuration) [IsProbabilityMeasure ν] (hs : MeasurePreserving shift ν ν),
        let q : Block (k+d)→ℝ := cylinderMass ν
        let hq := cylinderMass_is_flow ν hs
        ‖q-p‖<ε →
        (∃ x : V, ∀ y : V, exactBinaryObjective q hq x.val ≤ exactBinaryObjective q hq y.val) ∧
        ∀ x : V, (∀ y : V, exactBinaryObjective q hq x.val ≤ exactBinaryObjective q hq y.val) →
          2*M < quotientNorm (blockInteraction (x.val-base)) := by
  obtain ⟨d,p,hp,F,ε,hF,hε,hP,hlim,hex⟩ :=
    actual_one_stage_cylinder_neighborhood_escape Aminus r hr R hR W hAm hW a M ha hM
  refine ⟨d,p,hp,F,ε,hF,hε,hP,hlim,?_,?_⟩
  · have hm := (Metric.tendsto_nhds.mp hlim) ε hε
    obtain ⟨n,hn⟩ := hm.exists
    let f := liftBlock (show k≤k+d by omega) (Aminus+a • bond r)
    let ν := periodicThermalLaw f (n-d)
    refine ⟨ν,inferInstance,periodicThermalLaw_stationary _ _,?_⟩
    change ‖cylinderMass (periodicThermalLaw f (n-d))-p‖<ε
    rw [periodicThermalLaw_cylinderMass]
    exact (show ‖profileSeq (Aminus+a • bond r) n d-p‖<ε by rwa [dist_eq_norm] at hn)
  · intro ν _ hs
    exact hex (cylinderMass ν) (cylinderMass_is_flow ν hs)
#print axioms actual_stationary_cylinder_neighborhood_escape
end GibbsFit.Binary

