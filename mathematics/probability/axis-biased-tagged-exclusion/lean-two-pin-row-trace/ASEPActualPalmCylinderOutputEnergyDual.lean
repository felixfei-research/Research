import ASEPActualPalmSingletonConstantGeneratorLocal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmReflectedCylinderSingletonSumZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ∑x∈actualPalmCylinderSupport V,actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g {x}=0:=by
  let V':=actualPalmCylinderSupport V
  let s:=actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g
  obtain ⟨W,hW,hWzero⟩:=actualSingletonConstantCutGeneratorZeroLocal ρ p V V'
  have hs:∀B,¬B⊆V'→s B=0:=actualPalmCylinderGeneratorSupport ρ (actualPalmReflectRate p) V g hG
  have h:=actualPalmCylinderGeneratorAdjoint ρ p V W g (actualSingletonConstantCut W) hG (actualSingletonConstantCutSupport W)
  rw [actualPalmReflectedGeneratorRate] at h
  have hleft:actualCylinderCoefficientInner g (actualPalmCylinderGenerator ρ p W (actualSingletonConstantCut W))=0:=by
    rw [actualCylinderCoefficientInnerFiniteLeft V _ _ hG]
    apply Finset.sum_eq_zero
    intro B hB
    have hsub:=Finset.mem_powerset.mp hB
    by_cases he:B=∅
    · rw [he,actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 p W (actualSingletonConstantCut W) (actualSingletonConstantCutSupport W),mul_zero]
    · rw [hWzero B hsub (Finset.nonempty_iff_ne_empty.mpr he),mul_zero]
  rw [hleft,actualCylinderCoefficientInnerFiniteLeft V' _ _ hs] at h
  have hsum:(∑B∈V'.powerset,star (s B)*actualSingletonConstantCut W B)=∑x∈V',star (s {x}):=by
    simp_rw [actualSingletonConstantCut]
    have he:∀B∈V'.powerset,star (s B)*(if B.card=1∧B⊆W then 1 else 0)=if B.card=1 then star (s B) else 0:=by
      intro B hB
      have hBW: B⊆W:=(Finset.mem_powerset.mp hB).trans hW
      by_cases hc:B.card=1 <;> simp [hc,hBW]
    rw [Finset.sum_congr rfl he,←Finset.sum_filter]
    have heq:V'.powerset.filter (fun B=>B.card=1)=V'.image (fun x=>({x}:Finset Site)):=by
      ext B
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_image]
      constructor
      · intro ⟨hB,hc⟩
        obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp hc
        exact ⟨x,hB (by simp),rfl⟩
      · rintro ⟨x,hx,rfl⟩;simp [hx]
    rw [heq,Finset.sum_image]
    intro x hx y hy he' ; simpa using he'
  change 0=(∑B∈V'.powerset,star (s B)*actualSingletonConstantCut W B) at h
  rw [hsum] at h
  have hh:star (∑x∈V',s {x})=0:=by rw [star_sum,←h]
  exact star_injective (by simpa only [star_zero] using hh)

theorem actualPalmReflectedCylinderOutputEnergyDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ∃ C:ℝ,0≤C∧∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ a.1 (actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hG)‖≤C*Real.sqrt (actualPalmGraphEnergy a):=by
  exact actualPalmFiniteCenteredSourceDual ρ hρ hρ1 p hp hpos hx hy _ (actualPalmCylinderSupport V)
    (actualPalmCylinderGeneratorSupport ρ (actualPalmReflectRate p) V g hG)
    (actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 (actualPalmReflectRate p) V g hG)
    (actualPalmReflectedCylinderSingletonSumZero ρ hρ hρ1 p V g hG)

#print axioms actualPalmReflectedCylinderSingletonSumZero
#print axioms actualPalmReflectedCylinderOutputEnergyDual
end
end ASEPTwoPin
