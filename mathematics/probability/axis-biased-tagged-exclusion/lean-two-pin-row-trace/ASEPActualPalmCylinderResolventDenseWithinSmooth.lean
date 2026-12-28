import ASEPActualPalmHilbertAnalyticRangeWithinSmooth
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderResolventOrthogonalPairZeroFromWithinSmooth (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hm:actualDegreeAtMost m g) (h:GlobalCloudL2) (P:ℝ→GlobalCloudL2→GlobalCloudL2)
    (lam:ℝ) (hlam:0<lam) (ho:h∈(actualPalmCylinderResolventRange ρ p lam)ᗮ)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hDiff:∀h:GlobalCloudL2,∀t>0,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x=>(inner ℂ h (P x (actualPalmCylinderLp V g hG))).re) (Set.Icc 0 t))
    (hDer:∀h:GlobalCloudL2,∀t:ℝ,0<t→∀n:ℕ,∀x∈Set.Icc 0 t,iteratedDerivWithin n (fun y=>(inner ℂ h (P y (actualPalmCylinderLp V g hG))).re) (Set.Icc 0 t) x=
       (inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re):
    inner ℂ h (actualPalmCylinderLp V g hG)=0:=by
  have hh:∀w:GlobalCloudL2,w∈(actualPalmCylinderResolventRange ρ p lam)ᗮ→
      (inner ℂ w (actualPalmCylinderLp V g hG)).re=0:=by
    intro w hw
    exact actualPalmHilbertAnalyticRangePairFromWithinSmooth ρ hρ hρ1 p V m g hG hm w P lam hlam hP hP0
      (actualPalmCylinderResolventOrthogonalRecurrence ρ p lam w hw V m g hG hm) (hDiff w) (hDer w)
  apply Complex.ext
  · exact hh h ho
  · have hi:=hh (Complex.I • h) (Submodule.smul_mem _ _ ho)
    rw [inner_smul_left] at hi
    simpa [Complex.mul_re] using hi


theorem actualPalmCylinderResolventDenseFromWithinDerivativesSmooth (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (P:ℝ→GlobalCloudL2→GlobalCloudL2) (lam:ℝ) (hlam:0<lam)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hDiff:∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (h:GlobalCloudL2),
      ∀t>0,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x=>(inner ℂ h (P x (actualPalmCylinderLp V g hG))).re) (Set.Icc 0 t))
    (hDer:∀(V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g)
      (h:GlobalCloudL2),∀t:ℝ,0<t→∀n:ℕ,∀x∈Set.Icc 0 t,iteratedDerivWithin n (fun y=>(inner ℂ h (P y (actualPalmCylinderLp V g hG))).re) (Set.Icc 0 t) x=
       (inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re):
    (actualPalmCylinderResolventRange ρ p lam).topologicalClosure=⊤:=by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro h hh
  rw [Submodule.mem_bot]
  apply lp.ext
  funext B
  let g:Finset Site→ℂ:=fun A=>if A=B then 1 else 0
  have hG:∀A,¬A⊆B→g A=0:=by intro A hA;unfold g;rw [if_neg (by intro e; subst A; exact hA (Finset.Subset.refl B))]
  have hm:actualDegreeAtMost B.card g:=by
    intro A hA
    unfold g
    rw [if_neg (by intro e;subst A;omega)]
  have H:=actualPalmCylinderResolventOrthogonalPairZeroFromWithinSmooth ρ hρ hρ1 p B B.card g hG hm h P lam hlam hh hP hP0
    (hDiff B g hG) (hDer B B.card g hG hm)
  rw [lp.inner_eq_tsum] at H
  have he:∀A,inner ℂ (h A) ((actualPalmCylinderLp B g hG) A)=if A=B then star (h B) else 0:=by
    intro A
    change inner ℂ (h A) (g A)=_
    unfold g
    split_ifs with hAB
    · subst A;simp [RCLike.inner_apply]
    · simp
  simp_rw [he,tsum_ite_eq] at H
  have hzero: h B=0:=by exact star_eq_zero.mp H
  exact hzero
#print axioms actualPalmCylinderResolventOrthogonalPairZeroFromWithinSmooth
#print axioms actualPalmCylinderResolventDenseFromWithinDerivativesSmooth
end
end ASEPTwoPin
