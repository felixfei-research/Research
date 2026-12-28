import ASEPActualBulkFiniteCloudBond
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBulkFiniteCloudBondLift (S:Finset Site) (a b:Site) (hab:a≠b)
    (ha:a∉S) (hb:b∉S) (g:Finset Site→ℂ)
    (ρ s p q:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)):
    actualBulkSpectatorForm ρ s p q (actualSiteSpectatorCoefficients S a b g)=
      (p+q)/4*(∑ B∈(insert a (insert b S)).powerset,‖g B-g (swapSet a b B)‖^2):=by
  rw [actualBulkSpectatorSiteFormExact S a b g ρ s p q hs hχ]
  rw [actualFiniteCloudBondSum S a b hab ha hb g]

theorem actualBulkFiniteSupportDirichlet (S:Finset Site) (a b:Site) (hab:a≠b)
    (ha:a∉S) (hb:b∉S) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆insert a (insert b S)→g B=0)
    (ρ s p q:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (hp:0≤p) (hq:0≤q):
    ENNReal.ofReal (actualBulkSpectatorForm ρ s p q (actualSiteSpectatorCoefficients S a b g))=
      ENNReal.ofReal ((p+q)/4)*(∑'n:ℕ,actualBondEnergy n g a b):=by
  let V:=insert a (insert b S)
  let Δ:=fun B:Finset Site=>g B-g (swapSet a b B)
  have hd:∀B,B∉V.powerset→Δ B=0:=by
    intro B hB
    have hB0:¬B⊆V:=fun h=>hB (Finset.mem_powerset.2 h)
    have hswap:¬swapSet a b B⊆V:=by
      intro h
      have hh:=swapSet_subset V a b (by simp [V]) (by simp [V]) (swapSet a b B) h
      rw [swapSet_inv] at hh
      exact hB0 hh
    unfold Δ
    rw [hG B hB0,hG _ hswap,sub_self]
  rw [actualBulkFiniteCloudBondLift S a b hab ha hb g ρ s p q hs hχ,
    ENNReal.ofReal_mul (by positivity)]
  apply congrArg (fun z:ℝ≥0∞=>ENNReal.ofReal ((p+q)/4)*z)
  have he:(∑'n:ℕ,actualBondEnergy n g a b)=(∑'B:Finset Site,ENNReal.ofReal (‖Δ B‖^2)):=
    actualHomogeneousMassDisintegration Δ
  rw [he,tsum_eq_sum (s:=V.powerset)]
  · rw [ENNReal.ofReal_sum_of_nonneg fun _ _=>sq_nonneg _]
  · intro B hB
    rw [hd B hB]
    simp

#print axioms actualBulkFiniteSupportDirichlet
end
end ASEPTwoPin
