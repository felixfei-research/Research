import ASEPActualReferenceFiberResolventPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualReferenceFiberPaperEnergy (n:ℕ) (lam:ℝ) (f:Finset Site→ℂ):ℝ:=
  lam*(actualFiberMass n f).toReal+(1/4)*(actualFiberEnergy n f).toReal

theorem actualReferenceFiberDualCauchy (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hfM:actualFiberMass n f≠⊤) (hfE:actualFiberEnergy n f≠⊤)
    (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤)
    (he:∀B:Finset Site,B.card=n→f B=(lam:ℂ)*g B+((t/2:ℝ):ℂ)*actualReferenceQ0 n g B):
    let dual:=(actualReferenceFiberMassInner n g f).re
    0≤dual ∧ (actualFiberMass n f).toReal≤Real.sqrt t*
      Real.sqrt (actualReferenceFiberPaperEnergy n lam f)*Real.sqrt dual:=by
  intro dual
  let F:=actualReferenceFiberPacked n lam (t/2) f hfM hfE
  let G:=actualReferenceFiberPacked n lam (t/2) g hgM hgE
  have hFG:inner ℂ F G=((actualFiberMass n f).toReal:ℂ):=by
    rw [actualReferenceFiberPackedInner_eq n hn lam (t/2) hlam.le (by positivity) χ f g hf hg hχ hfM hfE hgM hgE]
    rw [actualReferenceFiberResolventInner_eq n hn lam (t/2) χ f g f hg hχ hfM hgM hgE he,
      actualReferenceFiberMassInner_diag n f hfM]
  have hGG:inner ℂ G G=actualReferenceFiberMassInner n g f:=by
    rw [actualReferenceFiberPackedInner_eq n hn lam (t/2) hlam.le (by positivity) χ g g hg hg hχ hgM hgE hgM hgE]
    exact actualReferenceFiberResolventInner_eq n hn lam (t/2) χ g g f hg hχ hgM hgM hgE he
  have hGnorm:‖G‖^2=dual:=by
    have h:=congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) G)
    change (inner ℂ G G).re=(((‖G‖:ℝ):ℂ)^2).re at h
    rw [←Complex.ofReal_pow,Complex.ofReal_re,hGG] at h
    exact h.symm
  have hd:0≤dual:=hGnorm ▸ sq_nonneg _
  have hG:‖G‖=Real.sqrt dual:=by rw [←hGnorm,Real.sqrt_sq (norm_nonneg _)]
  have hF:‖F‖≤Real.sqrt t*Real.sqrt (actualReferenceFiberPaperEnergy n lam f):=by
    have hA:0≤actualReferenceFiberPaperEnergy n lam f:=by unfold actualReferenceFiberPaperEnergy;positivity
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [actualReferenceFiberPackedNorm_sq n lam (t/2) hlam.le (by positivity) f hfM hfE,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hA]
    unfold actualReferenceFiberPaperEnergy
    have hm:=mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hlam.le (ENNReal.toReal_nonneg (a:=actualFiberMass n f)))
    nlinarith
  refine ⟨hd,?_⟩
  have hCS:‖(inner ℂ F G)‖≤‖F‖*‖G‖:=norm_inner_le_norm _ _
  rw [hFG,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,hG] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_right hF (Real.sqrt_nonneg _))

#print axioms actualReferenceFiberDualCauchy
end
end ASEPTwoPin
