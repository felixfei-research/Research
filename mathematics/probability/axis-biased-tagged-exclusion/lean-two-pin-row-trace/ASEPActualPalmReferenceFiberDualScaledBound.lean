import ASEPActualPalmReferenceFiberDualMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1500000

theorem actualReferenceFiberDualScaledMassBound (n:ℕ) (hn:0<n) (lam μ t:ℝ) (hlam:0<lam) (hμ:0<μ) (ht:1≤t)
    (hm:lam≤μ) (s:ℝ) (hs:0≤s) (χ:(Fin 2→ℤ)→ℂ) (f g h:Finset Site→ℂ)
    (hg:actualFiberCovariant χ g) (hh:actualFiberCovariant χ h) (hχ:∀p,‖χ p‖=1)
    (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤)
    (hhM:actualFiberMass n h≠⊤) (hhE:actualFiberEnergy n h≠⊤)
    (he:∀ B:Finset Site,B.card=n→f B=(lam:ℂ)*g B+((t/2:ℝ):ℂ)*actualReferenceQ0 n g B)
    (he':∀ B:Finset Site,B.card=n→(s:ℂ)*f B=(μ:ℂ)*h B+((t/2:ℝ):ℂ)*actualReferenceQ0 n h B):
    actualReferenceFiberAuxEnergy n μ t h≤s^2*actualReferenceFiberAuxEnergy n lam t g:=by
  let G:=actualReferenceFiberPacked n lam (t/2) g hgM hgE
  let H:=actualReferenceFiberPacked n lam (t/2) h hhM hhE
  have heq:inner ℂ H G=actualReferenceFiberMassInner n h f:=by
    rw [actualReferenceFiberPackedInner_eq n hn lam (t/2) hlam.le (by positivity) χ h g hh hg hχ hhM hhE hgM hgE]
    exact actualReferenceFiberResolventInner_eq n hn lam (t/2) χ h g f hg hχ hhM hgM hgE he
  have hD:=actualReferenceFiber_inverse_dual_complex n hn μ t hμ ht χ (fun B=>(s:ℂ)*f B) h hh hχ hhM hhE he'
  have hScale:actualReferenceFiberMassInner n h (fun B=>(s:ℂ)*f B)=(s:ℂ)*actualReferenceFiberMassInner n h f:=by
    unfold actualReferenceFiberMassInner
    rw [←tsum_mul_left]
    apply tsum_congr;intro B;ring
  rw [hScale,←heq] at hD
  let e:=actualReferenceFiberAuxEnergy n μ t h
  let E:=actualReferenceFiberAuxEnergy n lam t g
  have hG:‖G‖^2=E:=by unfold G E actualReferenceFiberAuxEnergy;rw [actualReferenceFiberPackedNorm_sq _ _ _ hlam.le (by positivity)];ring
  have hH:‖H‖^2≤e:=by
    unfold H e actualReferenceFiberAuxEnergy
    rw [actualReferenceFiberPackedNorm_sq _ _ _ hlam.le (by positivity)]
    have h:=mul_le_mul_of_nonneg_right hm (ENNReal.toReal_nonneg (a:=actualFiberMass n h))
    linarith
  have he0:0≤e:=by unfold e actualReferenceFiberAuxEnergy;positivity
  have hE0:0≤E:=hG ▸ sq_nonneg _
  have hbound:e≤s*(‖H‖*‖G‖):=by
    have h:=norm_inner_le_norm (𝕜:=ℂ) H G
    have hD':‖(s:ℂ)*inner ℂ H G‖=e:=by rw [hD,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he0]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at hD'
    exact hD' ▸ mul_le_mul_of_nonneg_left h hs
  have hsq:e^2≤s^2*e*E:=by
    apply ((sq_le_sq₀ he0 (by positivity)).2 hbound).trans
    rw [mul_pow,mul_pow,hG,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH hE0) (sq_nonneg _)
  by_contra! h
  have hp:0<e:=lt_of_le_of_lt (by positivity) h
  nlinarith [mul_pos hp (sub_pos.mpr h)]

#print axioms actualReferenceFiberDualScaledMassBound
end
end ASEPTwoPin
