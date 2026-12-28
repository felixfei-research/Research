import ASEPActualCutoffCountDominated
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDegreeBoundedCutoff (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):Finset Site→ℂ:=
  if hn:0<n then actualPhysicalBoundedMultiplier n hn p hp hb g hg else g

theorem actualDegreeBoundedCutoffMass (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualDegreeBoundedCutoff n p hp hb g hg)≤homogeneousSqMass n g:=by
  unfold actualDegreeBoundedCutoff
  split_ifs with h
  · exact actualPhysicalBoundedMultiplierMass _ _ _ _ _ _ _
  · exact le_rfl

theorem actualDegreeBoundedCutoffStrong (n:ℕ) (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hb:∀i z,0≤p i z∧p i z≤1) (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1))
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Tendsto (fun i=>homogeneousSqMass n (fun B=>actualDegreeBoundedCutoff n (p i) (hp i) (hb i) g hg B-g B)) atTop (𝓝 0):=by
  by_cases h:0<n
  · simpa [actualDegreeBoundedCutoff,h] using actualPhysicalBoundedMultiplierStrongMass n h p hp hb hlim g hg
  · simp only [actualDegreeBoundedCutoff,h]
    have he:homogeneousSqMass n (fun _:Finset Site=>(0:ℂ))=0:=by unfold homogeneousSqMass;simp
    simp [he]

theorem actualGlobalDegreeBoundedCutoffStrong (p:ℕ→ℕ→UnitTorus2→ℝ) (hp:∀i n,Measurable (p i n))
    (hb:∀i n z,0≤p i n z∧p i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1))
    (g:ℕ→Finset Site→ℂ) (hg:∀n,Summable fun B=>‖g n B‖^2)
    (hm:(∑'n,homogeneousSqMass n (g n))≠⊤):
    Tendsto (fun i=>∑' n,homogeneousSqMass n (fun B=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B-g n B)) atTop (𝓝 0):=by
  let M:=fun n=>homogeneousSqMass n (g n)
  let F:=fun i n=>homogeneousSqMass n (fun B=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B-g n B)
  have hM:∀n,M n≠⊤:=fun n=>ne_top_of_le_ne_top hm (ENNReal.le_tsum n)
  have hF:∀i n,F i n≤4*M n:=by
    intro i n
    apply (homogeneousSqMass_sub _ _ _).trans
    apply (mul_le_mul_left' (add_le_add_right (actualDegreeBoundedCutoffMass n (p i n) (hp i n) (hb i n) (g n) (hg n)) _) 2).trans
    ring_nf
    exact le_rfl
  have hFt:∀i n,F i n≠⊤:=fun i n=>ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (hM n)) (hF i n)
  have hMs:Summable fun n=>(M n).toReal:=ENNReal.summable_toReal hm
  let f:=fun i n=>(F i n).toReal
  let b:=fun n=>4*(M n).toReal
  have hfb:∀i n,f i n≤b n:=by
    intro i n
    have h:=(ENNReal.toReal_le_toReal (hFt i n) (ENNReal.mul_ne_top (by finiteness) (hM n))).2 (hF i n)
    simpa [f,b,ENNReal.toReal_mul] using h
  have hfLim:∀n,Tendsto (fun i=>f i n) atTop (𝓝 0):=by
    intro n
    have h:=actualDegreeBoundedCutoffStrong n (fun i=>p i n) (fun i=>hp i n) (fun i=>hb i n) (hlim n) (g n) (hg n)
    simpa [f,F] using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp h
  have h:=actualSummableDominatedCount f b (hMs.mul_left 4) (fun _=>by dsimp [b];positivity)
    (fun _ _=>ENNReal.toReal_nonneg) hfb hfLim
  change Tendsto (fun i=>∑'n,F i n) atTop (𝓝 0)
  have he:∀i,(∑'n,F i n)=ENNReal.ofReal (∑'n,f i n):=by
    intro i
    have hfS:Summable (f i):=Summable.of_nonneg_of_le (fun _=>ENNReal.toReal_nonneg) (hfb i) (hMs.mul_left 4)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>ENNReal.toReal_nonneg) hfS]
    apply tsum_congr
    intro n
    exact (ENNReal.ofReal_toReal (hFt i n)).symm
  simp_rw [he]
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

#print axioms actualDegreeBoundedCutoffMass
#print axioms actualGlobalDegreeBoundedCutoffStrong
end
end ASEPTwoPin
