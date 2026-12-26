import LondonActualPairTensorShiftedForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 26000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I A B:Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Every actual parity-adapted one-body Galerkin pair supplies
literal physical two-body odd/odd modes at the *sum* of the actual
shifted local form eigenvalues. Thus the denominator in the
finite physical C6 trace is not an externally supplied spectrum. -/
theorem actual_london_odd_galerkin_modes (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (L R:ℝ)(hL:0<L)(hR:0<R)
    (W₁ W₂:E→ℝ)(hW₁:Measurable W₁)(hW₂:Measurable W₂)
    {δ₁ δ₂:ℝ}(hδ₁:0≤δ₁)(hδ₂:0≤δ₂)
    (hB₁:∀x,0≤W₁ x ∧ W₁ x≤δ₁)(hB₂:∀x,0≤W₂ x ∧ W₂ x≤δ₂)
    (e₁ e₂:ℝ)(u:A→LondonAtomicH1Graph μ)(v:B→LondonAtomicH1Graph μ)
    (hu:∀i,u i∈londonAtomicDirichlet μ L ∧ londonAtomicReflection μ (u i)= -(u i))
    (hv:∀j,v j∈londonAtomicDirichlet μ R ∧ londonAtomicReflection μ (v j)= -(v j))
    (au:A→ℝ)(av:B→ℝ)(hau:∀i,0<au i)(hav:∀j,0<av j)
    (hMu:∀i j,⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0)
    (hMv:∀i j,⟪(v i).1,(v j).1⟫_ℝ=if i=j then 1 else 0)
    (hQu:∀i j,londonNeutralBilinear μ W₁ hW₁ hδ₁ hB₁ (u i) (u j)-e₁*⟪(u i).1,(u j).1⟫_ℝ=if i=j then au i else 0)
    (hQv:∀i j,londonNeutralBilinear μ W₂ hW₂ hδ₂ hB₂ (v i) (v j)-e₂*⟪(v i).1,(v j).1⟫_ℝ=if i=j then av i else 0)
    {δ:ℝ}(hδ:0≤δ)(hSmall:δ<1/4)
    (hWM:∀p:E×E,|W₁ p.1+W₂ p.2+e₁+e₂|≤δ):
    let W:=fun p:E×E=>W₁ p.1+W₂ p.2+e₁+e₂
    let hW:Measurable W:=((hW₁.comp measurable_fst).add (hW₂.comp measurable_snd)).add measurable_const |>.add measurable_const
    ∃P:A×B→LondonOddH μ hDim b,
      (∀k,P k∈londonOddDirichletSubspace μ hDim b L R) ∧
      (∀k,londonEnergyL2Embedding (P k)=londonL2Tensor μ (u k.1).1 (v k.2).1) ∧
      (∀k l,⟪londonEnergyL2Embedding (P k),londonEnergyL2Embedding (P l)⟫_ℝ=if k=l then 1 else 0) ∧
      (∀k:A×B,0<au k.1+av k.2) ∧
      (∀k l,londonOddShiftedForm μ hDim b W hW hδ hWM (P k) (P l)=if k=l then au k.1+av k.2 else 0):=by
  classical
  intro W hW
  have H(k:A×B):∃P:LondonOddH μ hDim b,P∈londonOddDirichletSubspace μ hDim b L R ∧
      londonEnergyPhysicalGraph P=londonPairTensorGraph μ b (u k.1) (v k.2):=
    (actual_london_odd_pair_tensor_closed μ hDim b L R hL hR _ _ (hu k.1).1 (hv k.2).1 (hu k.1).2 (hv k.2).2).exists
  choose P hP hG using H
  have hL2(k:A×B):londonEnergyL2Embedding (P k)=londonL2Tensor μ (u k.1).1 (v k.2).1:=congrArg Prod.fst (hG k)
  refine ⟨P,hP,hL2,?_,fun k=>add_pos (hau _) (hav _),?_⟩
  · intro k l
    rw [hL2,hL2,actual_london_l2_tensor_inner μ,hMu,hMv]
    rcases k with ⟨i,j⟩
    rcases l with ⟨k,l⟩
    by_cases H₁:i=k <;> by_cases H₂:j=l <;> simp [H₁,H₂]
  · intro k l
    unfold londonOddShiftedForm
    rw [london_odd_bounded_multiplier_pairing μ W hW hδ hWM]
    change ⟪P k,P l⟫_ℝ-(∫p:E×E,(W₁ p.1+W₂ p.2+e₁+e₂)*(londonEnergyL2Embedding (P k)) p*(londonEnergyL2Embedding (P l)) p ∂μ.prod μ)=_
    rw [actual_london_pair_tensor_shifted_bilinear μ hDim b L R hL hR W₁ W₂ hW₁ hW₂ hδ₁ hδ₂ hB₁ hB₂ e₁ e₂
      (u k.1) (v k.2) (u l.1) (v l.2) (hu k.1).1 (hv k.2).1 (hu l.1).1 (hv l.2).1
      (hu k.1).2 (hv k.2).2 (hu l.1).2 (hv l.2).2 (P k) (P l) (hG k) (hG l),
      hQu,hQv,hMu,hMv]
    rcases k with ⟨i,j⟩
    rcases l with ⟨k,l⟩
    by_cases H₁:i=k <;> by_cases H₂:j=l <;> simp [H₁,H₂]

/-- The physical C6 inverse trace controls the actual odd-odd
Galerkin coefficient sum without any separate tensor-mode embedding
or sum-eigenvalue identity hypotheses. -/
theorem actual_london_odd_galerkin_dipole_trace (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (L R:ℝ)(hL:0<L)(hR:0<R)
    (W₁ W₂:E→ℝ)(hW₁:Measurable W₁)(hW₂:Measurable W₂)
    {δ₁ δ₂:ℝ}(hδ₁:0≤δ₁)(hδ₂:0≤δ₂)
    (hB₁:∀x,0≤W₁ x ∧ W₁ x≤δ₁)(hB₂:∀x,0≤W₂ x ∧ W₂ x≤δ₂)
    (e₁ e₂:ℝ)(u:A→LondonAtomicH1Graph μ)(v:B→LondonAtomicH1Graph μ)
    (hu:∀i,u i∈londonAtomicDirichlet μ L ∧ londonAtomicReflection μ (u i)= -(u i))
    (hv:∀j,v j∈londonAtomicDirichlet μ R ∧ londonAtomicReflection μ (v j)= -(v j))
    (au:A→ℝ)(av:B→ℝ)(hau:∀i,0<au i)(hav:∀j,0<av j)
    (hMu:∀i j,⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0)
    (hMv:∀i j,⟪(v i).1,(v j).1⟫_ℝ=if i=j then 1 else 0)
    (hQu:∀i j,londonNeutralBilinear μ W₁ hW₁ hδ₁ hB₁ (u i) (u j)-e₁*⟪(u i).1,(u j).1⟫_ℝ=if i=j then au i else 0)
    (hQv:∀i j,londonNeutralBilinear μ W₂ hW₂ hδ₂ hB₂ (v i) (v j)-e₂*⟪(v i).1,(v j).1⟫_ℝ=if i=j then av i else 0)
    {δ:ℝ}(hδ:0≤δ)(hSmall:δ<1/4)(hWM:∀p:E×E,|W₁ p.1+W₂ p.2+e₁+e₂|≤δ)
    (y:Lp ℝ 2 (μ.prod μ))(x:LondonOddH μ hDim b)
    (hx:x∈londonOddDirichletSubspace μ hDim b L R)
    (hEq:∀z:LondonOddH μ hDim b,z∈londonOddDirichletSubspace μ hDim b L R→
      ⟪x,z⟫_ℝ-(∫p:E×E,(W₁ p.1+W₂ p.2+e₁+e₂)*(londonEnergyL2Embedding x) p*(londonEnergyL2Embedding z) p ∂μ.prod μ)=
        ⟪y,londonEnergyL2Embedding z⟫_ℝ):
      (∑i:A,∑j:B,(⟪y,londonL2Tensor μ (u i).1 (v j).1⟫_ℝ)^2/(au i+av j))≤⟪y,londonEnergyL2Embedding x⟫_ℝ:=by
  let W:=fun p:E×E=>W₁ p.1+W₂ p.2+e₁+e₂
  have hW:Measurable W:=((hW₁.comp measurable_fst).add (hW₂.comp measurable_snd)).add measurable_const |>.add measurable_const
  obtain ⟨P,hP,hL2,_,hPos,hOrth⟩:=actual_london_odd_galerkin_modes μ hDim b L R hL hR W₁ W₂ hW₁ hW₂ hδ₁ hδ₂ hB₁ hB₂
    e₁ e₂ u v hu hv au av hau hav hMu hMv hQu hQv hδ hSmall hWM
  have H:=actual_london_local_galerkin_trace μ hDim b L R W hW hδ hSmall hWM y x hx hEq P hP
    (fun k:A×B=>au k.1+av k.2) hPos hOrth
  simp_rw [hL2] at H
  rwa [Fintype.sum_prod_type] at H
#print axioms actual_london_odd_galerkin_modes
#print axioms actual_london_odd_galerkin_dipole_trace
end
end LondonLower
