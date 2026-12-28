import ASEPActualPalmHilbertAnalyticRange
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmCylinderGeneratorLp (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):GlobalCloudL2:=
  actualPalmCylinderLp _ _ (actualPalmCylinderGeneratorSupport ρ p V g hG)

def actualPalmCylinderResolventRange (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ):Submodule ℂ GlobalCloudL2:=
  Submodule.span ℂ {u|∃(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
    u=(lam:ℂ) • actualPalmCylinderLp V g hG-actualPalmCylinderGeneratorLp ρ p V g hG}

theorem actualPalmCylinderResolventOrthogonalRecurrence (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ) (h:GlobalCloudL2)
    (ho:h∈(actualPalmCylinderResolventRange ρ p lam)ᗮ)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g) (n:ℕ):
    inner ℂ h (actualPalmCylinderIterateLp ρ p V m g hG hm (n+1))=
      (lam:ℂ)*inner ℂ h (actualPalmCylinderIterateLp ρ p V m g hG hm n):=by
  let q:=actualPalmCylinderIterate ρ p V g n
  have hq:∀B,¬B⊆q.1→q.2 B=0:=(actualPalmCylinderIterateSupportDegree ρ p V m g hG hm n).1
  let u:GlobalCloudL2:=(lam:ℂ) • actualPalmCylinderLp q.1 q.2 hq-actualPalmCylinderGeneratorLp ρ p q.1 q.2 hq
  have hu:u∈actualPalmCylinderResolventRange ρ p lam:=Submodule.subset_span ⟨q.1,q.2,hq,rfl⟩
  have hz:inner ℂ h u=0:=by
    rw [←inner_conj_symm]; rw [ho u hu]; simp
  unfold u at hz
  rw [inner_sub_right,inner_smul_right,sub_eq_zero] at hz
  exact hz.symm

theorem actualPalmCylinderResolventOrthogonalPairZero (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hm:actualDegreeAtMost m g) (h:GlobalCloudL2) (P:ℝ→GlobalCloudL2→GlobalCloudL2)
    (lam:ℝ) (hlam:0<lam) (ho:h∈(actualPalmCylinderResolventRange ρ p lam)ᗮ)
    (hP:∀t>0,∀u,‖P t u‖≤‖u‖)
    (hDiff:∀h:GlobalCloudL2,∀x>0,ContDiffAt ℝ ⊤ (fun t=>(inner ℂ h (P t (actualPalmCylinderLp V g hG))).re) x)
    (hDer:∀h:GlobalCloudL2,∀n:ℕ,∀x>0,iteratedDeriv n (fun t=>(inner ℂ h (P t (actualPalmCylinderLp V g hG))).re) x=
       (inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re)
    (hTaylor:∀t>0,∀k:ℕ,
      ‖P t (actualPalmCylinderLp V g hG)-
        ∑n∈Finset.range k,((t^n/(n.factorial:ℝ):ℝ):ℂ) • actualPalmCylinderIterateLp ρ p V m g hG hm n‖≤
      actualPalmTaylorEnvelope m ((26*(∑j:Fin 4,|p j|))*t) k * ‖actualPalmCylinderLp V g hG‖):
    inner ℂ h (actualPalmCylinderLp V g hG)=0:=by
  have hh:∀w:GlobalCloudL2,w∈(actualPalmCylinderResolventRange ρ p lam)ᗮ→
      (inner ℂ w (actualPalmCylinderLp V g hG)).re=0:=by
    intro w hw
    exact actualPalmHilbertAnalyticRangePair ρ hρ hρ1 p V m g hG hm w P lam hlam hP
      (actualPalmCylinderResolventOrthogonalRecurrence ρ p lam w hw V m g hG hm) (hDiff w) (hDer w) hTaylor
  apply Complex.ext
  · exact hh h ho
  · have hi:=hh (Complex.I • h) (Submodule.smul_mem _ _ ho)
    rw [inner_smul_left] at hi
    simpa [Complex.mul_re] using hi


theorem actualPalmCylinderResolventDenseFromSemigroupInterface (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (P:ℝ→GlobalCloudL2→GlobalCloudL2) (lam:ℝ) (hlam:0<lam)
    (hP:∀t>0,∀u,‖P t u‖≤‖u‖)
    (hDiff:∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (h:GlobalCloudL2),
      ∀x>0,ContDiffAt ℝ ⊤ (fun t=>(inner ℂ h (P t (actualPalmCylinderLp V g hG))).re) x)
    (hDer:∀(V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g)
      (h:GlobalCloudL2),∀n:ℕ,∀x>0,iteratedDeriv n (fun t=>(inner ℂ h (P t (actualPalmCylinderLp V g hG))).re) x=
       (inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re)
    (hTaylor:∀(V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g),
      ∀t>0,∀k:ℕ,
      ‖P t (actualPalmCylinderLp V g hG)-
        ∑n∈Finset.range k,((t^n/(n.factorial:ℝ):ℝ):ℂ) • actualPalmCylinderIterateLp ρ p V m g hG hm n‖≤
      actualPalmTaylorEnvelope m ((26*(∑j:Fin 4,|p j|))*t) k * ‖actualPalmCylinderLp V g hG‖):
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
  have H:=actualPalmCylinderResolventOrthogonalPairZero ρ hρ hρ1 p B B.card g hG hm h P lam hlam hh hP
    (hDiff B g hG) (hDer B B.card g hG hm) (hTaylor B B.card g hG hm)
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
#print axioms actualPalmCylinderResolventOrthogonalRecurrence
#print axioms actualPalmCylinderResolventOrthogonalPairZero
#print axioms actualPalmCylinderResolventDenseFromSemigroupInterface
end
end ASEPTwoPin
