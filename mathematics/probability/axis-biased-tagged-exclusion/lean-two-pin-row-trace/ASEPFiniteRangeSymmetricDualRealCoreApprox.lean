import ASEPFiniteRangeSymmetricCylinderMaximal
import ASEPFiniteRangeRealPhysicalResolvent
import ASEPActualPalmSymmetricDualRealCoreApprox
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeSymmetricRateNonneg (p:Site→ℝ) (hp:∀z,0≤p z):∀z,0≤asepFiniteRangeSymmetricRate p z:=by
  intro z;unfold asepFiniteRangeSymmetricRate; exact div_nonneg (add_nonneg (hp z) (hp (-z))) (by norm_num)

theorem asepFiniteRangeSymmetricRateSum (D:Finset Site) (hSym:∀z,-z∈D↔z∈D) (p:Site→ℝ):
    ∑z∈D,asepFiniteRangeSymmetricRate p z = ∑z∈D,p z:=by
  have hImage:D.image (fun z=>-z)=D:=by
    ext z
    constructor
    · intro hz; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz; exact (hSym x).2 hx
    · intro hz; exact Finset.mem_image.mpr ⟨-z,(hSym z).2 hz,neg_neg z⟩
  have HH:∑z∈D,p (-z)=∑z∈D,p z:=by
    calc
      _=∑z∈D.image (fun z=>-z),p z:=by rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)]
      _=_:=by rw [hImage]
  unfold asepFiniteRangeSymmetricRate
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul,Finset.sum_add_distrib,HH]
  ring

theorem asepFiniteRangeCylinderSymmetricEnergy (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmGraphEnergy (actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D (asepFiniteRangeSymmetricRate p) V g hg)=
    actualPalmGraphEnergy (actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg):=by
  have H:=asepFiniteRangeCylinderReflectedEnergyEqual D hD hSym ρ p V g hg
  have he:asepFiniteRangeCylinderGeneratorLp ρ D (asepFiniteRangeSymmetricRate p) V g hg =
      (1/2:ℂ) • (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg+asepFiniteRangeCylinderGeneratorLp ρ D (fun z=>p (-z)) V g hg):=by
    apply lp.ext;funext B
    change asepFiniteRangeCylinderGenerator ρ D (asepFiniteRangeSymmetricRate p) V g B = (1/2:ℂ)*(asepFiniteRangeCylinderGenerator ρ D p V g B+asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g B)
    exact asepFiniteRangeCylinderSymmetricGeneratorPointwise D ρ p V g B
  unfold actualPalmGraphEnergy
  dsimp only
  rw [he,inner_smul_right,inner_add_right,Complex.mul_re,Complex.add_re,H]
  norm_num
  ring

theorem asepFiniteRangeSymmetricDualRealCylinderApprox (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (hf:actualPalmRealLp f=f) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a) (δ:ℝ) (hδ:0<δ):
    ∃V:Finset Site,∃g:Finset Site→ℂ,∃hg:∀B,¬B⊆V→g B=0,
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)∧
      ‖f+asepFiniteRangeCylinderGeneratorLp ρ D (asepFiniteRangeSymmetricRate p) V g hg‖<δ∧
      actualPalmGraphEnergy (actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)<C^2+δ:=by
  let s:=asepFiniteRangeSymmetricRate p
  have hs:=asepFiniteRangeSymmetricRateNonneg p hp
  have hspos:0<∑i∈D,s i:=by unfold s;rw [asepFiniteRangeSymmetricRateSum D hSym];exact hpos
  let lam:ℝ:=δ^2/(16*(C^2+1))
  have hlam:0<lam:=by unfold lam;positivity
  let a:=asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 s hs hspos lam hlam f
  have ha:=asepFiniteRangePhysicalResolventPairSpec D hD ρ hρ hρ1 s hs hspos lam hlam f
  change a∈(asepFiniteRangeCylinderGraph ρ D s).topologicalClosure∧(lam:ℂ)•a.1-a.2=f at ha
  let e:=actualPalmGraphEnergy a
  have he:0≤e:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD s hs hspos a ha.1)
  have henergy:lam*‖a.1‖^2+e=(inner ℂ a.1 f).re:=by
    rw [←ha.2,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [e,actualPalmGraphEnergy,Complex.mul_re,←Complex.ofReal_pow,sub_eq_add_neg]
  have hbound:=hC a ha.1
  have hmass:0≤lam*‖a.1‖^2:=mul_nonneg hlam.le (sq_nonneg _)
  have hRe:(inner ℂ a.1 f).re≤‖inner ℂ a.1 f‖:=Complex.re_le_norm _
  have hE:lam*‖a.1‖^2+e≤C^2:=by
    by_contra! h
    have hh:0<lam*‖a.1‖^2+e:=lt_of_le_of_lt (sq_nonneg C) h
    have hsq:(lam*‖a.1‖^2+e)^2≤‖inner ℂ a.1 f‖^2:=(sq_le_sq₀ hh.le (norm_nonneg _)).2 (henergy.le.trans hRe)
    nlinarith [mul_pos hh (sub_pos.mpr h),mul_nonneg (sq_nonneg C) hmass]
  have hAE:actualPalmGraphEnergy a≤C^2:=by linarith
  have herr:‖f+a.2‖<δ/2:=by
    rw [←ha.2]; have heq:(lam:ℂ)•a.1-a.2+a.2=(lam:ℂ)•a.1:=sub_add_cancel _ _
    rw [heq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlam]
    have hsqu:(lam*‖a.1‖)^2≤lam*C^2:=by nlinarith [mul_le_mul_of_nonneg_left (show lam*‖a.1‖^2≤C^2 by linarith) hlam.le]
    have hsmall:lam*C^2<(δ/2)^2:=by
      unfold lam
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity:0<16*(C^2+1))).2
      nlinarith [sq_pos_of_pos hδ,mul_nonneg (sq_nonneg δ) (sq_nonneg C)]
    exact (sq_lt_sq₀ (mul_nonneg hlam.le (norm_nonneg _)) (by positivity)).mp (hsqu.trans_lt hsmall)
  have hReal:=asepFiniteRangePhysicalResolventPairReal D hD ρ hρ hρ1 s hs hspos lam hlam f hf
  change actualPalmRealGraphPair a=a at hReal
  obtain ⟨V,g,hg,hRg,H⟩:=asepFiniteRangeRealGraphCylinderApproximation D hD ρ hρ hρ1 s hs hspos a ha.1
  rw [hReal] at H
  let q:=fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D s (V n) (g n) (hg n))
  have ht:Tendsto (fun n=>‖f+(q n).2‖) atTop (𝓝 ‖f+a.2‖):=(tendsto_const_nhds.add (continuous_snd.continuousAt.tendsto.comp H)).norm
  have hE':∀ᶠn:ℕ in atTop,‖f+(q n).2‖<δ:=ht.eventually (Iio_mem_nhds (herr.trans (by linarith)))
  have hG:Tendsto (fun n=>actualPalmGraphEnergy (q n)) atTop (𝓝 (actualPalmGraphEnergy a)):=
    actualPalmGraphEnergyContinuous.continuousAt.tendsto.comp H
  have hG':∀ᶠn:ℕ in atTop,actualPalmGraphEnergy (q n)<C^2+δ:=hG.eventually (Iio_mem_nhds (hAE.trans_lt (lt_add_of_pos_right _ hδ)))
  obtain ⟨n,hn,hne⟩:=(hE'.and hG').exists
  refine ⟨V n,g n,hg n,hRg n,hn,?_⟩
  rw [←asepFiniteRangeCylinderSymmetricEnergy D hD hSym ρ p (V n) (g n) (hg n)]
  exact hne

#print axioms asepFiniteRangeSymmetricRateNonneg
#print axioms asepFiniteRangeSymmetricRateSum
#print axioms asepFiniteRangeCylinderSymmetricEnergy
#print axioms asepFiniteRangeSymmetricDualRealCylinderApprox
end
end ASEPTwoPin
