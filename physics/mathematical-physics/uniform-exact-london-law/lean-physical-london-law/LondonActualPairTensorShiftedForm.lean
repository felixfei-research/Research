import LondonActualPairTensorClosedBilinear
import LondonActualLocalDipoleTracePhysical
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 23000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_neutral_shell_bilinear_integral (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (u v:Lp ℝ 2 μ):
    Integrable (fun x:E=>W x*u x*v x) μ ∧
      ⟪londonNeutralShellWeightCLM μ W hW hδ hB u,londonNeutralShellWeightCLM μ W hW hδ hB v⟫_ℝ=
        ∫x:E,W x*u x*v x ∂μ:=by
  let M:=londonNeutralShellWeightCLM μ W hW hδ hB
  have hAE(a:Lp ℝ 2 μ):∀ᵐx:E ∂μ,M a x=Real.sqrt (W x)*a x:=
    (london_bounded_scalar_multiplier_memLp μ (fun x:E=>Real.sqrt (W x)) (Real.continuous_sqrt.measurable.comp hW)
      (Real.sqrt_nonneg δ) (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hB x).2) a).coeFn_toLp
  have H:(fun x:E=>M u x*M v x)=ᶠ[ae μ](fun x=>W x*u x*v x):=by
    filter_upwards [hAE u,hAE v] with x hu hv
    rw [hu,hv,show Real.sqrt (W x)*u x*(Real.sqrt (W x)*v x)=(Real.sqrt (W x))^2*u x*v x by ring,
      Real.sq_sqrt (hB x).1]
  refine ⟨((Lp.memLp (M u)).integrable_mul (Lp.memLp (M v))).congr H,?_⟩
  rw [L2.inner_def]
  change (∫x:E,⟪M u x,M v x⟫_ℝ ∂μ)=_
  rw [integral_congr_ae (show (fun x:E=>⟪M u x,M v x⟫_ℝ)=ᶠ[ae μ](fun x=>M u x*M v x) by filter_upwards [] with x; simp [RCLike.inner_apply,mul_comm]),integral_congr_ae H]

lemma london_l2_mass_pairing (u v:Lp ℝ 2 μ):(∫x:E,u x*v x ∂μ)=⟪u,v⟫_ℝ:=by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,mul_comm]

/-- All bounded shell and energy shifts in the actual physical
two-body Galerkin form factor with the same real spectator overlaps,
not a hypothesized diagonal pair operator. -/
theorem actual_london_pair_tensor_shell_ledger
    (W₁ W₂:E→ℝ)(hW₁:Measurable W₁)(hW₂:Measurable W₂)
    {δ₁ δ₂:ℝ}(hδ₁:0≤δ₁)(hδ₂:0≤δ₂)
    (hB₁:∀x,0≤W₁ x ∧ W₁ x≤δ₁)(hB₂:∀x,0≤W₂ x ∧ W₂ x≤δ₂)
    (e₁ e₂:ℝ)(u v w y:Lp ℝ 2 μ):
    let F:=londonL2Tensor μ u v
    let G:=londonL2Tensor μ w y
    (∫p:E×E,(W₁ p.1+W₂ p.2+e₁+e₂)*F p*G p ∂μ.prod μ)=
      ⟪londonNeutralShellWeightCLM μ W₁ hW₁ hδ₁ hB₁ u,londonNeutralShellWeightCLM μ W₁ hW₁ hδ₁ hB₁ w⟫_ℝ*⟪v,y⟫_ℝ+
      ⟪u,w⟫_ℝ*⟪londonNeutralShellWeightCLM μ W₂ hW₂ hδ₂ hB₂ v,londonNeutralShellWeightCLM μ W₂ hW₂ hδ₂ hB₂ y⟫_ℝ+
      (e₁+e₂)*(⟪u,w⟫_ℝ*⟪v,y⟫_ℝ):=by
  intro F G
  have H1:=london_neutral_shell_bilinear_integral μ W₁ hW₁ hδ₁ hB₁ u w
  have H2:=london_neutral_shell_bilinear_integral μ W₂ hW₂ hδ₂ hB₂ v y
  have h1:Integrable (fun p:E×E=>(W₁ p.1*u p.1*w p.1)*(v p.2*y p.2)) (μ.prod μ):=
    H1.1.mul_prod ((Lp.memLp v).integrable_mul (Lp.memLp y))
  have h2:Integrable (fun p:E×E=>(u p.1*w p.1)*(W₂ p.2*v p.2*y p.2)) (μ.prod μ):=
    ((Lp.memLp u).integrable_mul (Lp.memLp w)).mul_prod H2.1
  have h3:Integrable (fun p:E×E=>(e₁+e₂)*((u p.1*w p.1)*(v p.2*y p.2))) (μ.prod μ):=
    (((Lp.memLp u).integrable_mul (Lp.memLp w)).mul_prod ((Lp.memLp v).integrable_mul (Lp.memLp y))).const_mul _
  have H:(fun p:E×E=>(W₁ p.1+W₂ p.2+e₁+e₂)*F p*G p)=ᶠ[ae (μ.prod μ)](fun p=>
      (W₁ p.1*u p.1*w p.1)*(v p.2*y p.2)+(u p.1*w p.1)*(W₂ p.2*v p.2*y p.2)+(e₁+e₂)*((u p.1*w p.1)*(v p.2*y p.2))):=by
    filter_upwards [london_l2_tensor_ae μ u v,london_l2_tensor_ae μ w y] with p hf hg
    change _=_
    rw [show F p=u p.1*v p.2 from hf,show G p=w p.1*y p.2 from hg]
    ring
  have H12:=integral_add h1 h2
  have H123:=integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at H12 H123
  rw [integral_congr_ae H,H123,H12,integral_const_mul,integral_prod_mul (fun x:E=>W₁ x*u x*w x) (fun x:E=>v x*y x),
    integral_prod_mul (fun x:E=>u x*w x) (fun x:E=>W₂ x*v x*y x),
    integral_prod_mul (fun x:E=>u x*w x) (fun x:E=>v x*y x),
    ←H1.2,←H2.2,london_l2_mass_pairing μ u w,london_l2_mass_pairing μ v y]

/-- In the actual local shifted odd/odd pair form, separated odd
mode tensors have the exact sum of the two shifted local atomic
forms. This is the decisive identification needed to insert the
finite physical diagonalizing families into the true C6 inverse. -/
theorem actual_london_pair_tensor_shifted_bilinear (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (L R:ℝ)(hL:0<L)(hR:0<R)
    (W₁ W₂:E→ℝ)(hW₁:Measurable W₁)(hW₂:Measurable W₂)
    {δ₁ δ₂:ℝ}(hδ₁:0≤δ₁)(hδ₂:0≤δ₂)
    (hB₁:∀x,0≤W₁ x ∧ W₁ x≤δ₁)(hB₂:∀x,0≤W₂ x ∧ W₂ x≤δ₂)
    (e₁ e₂:ℝ)(u v w y:LondonAtomicH1Graph μ)
    (hu:u∈londonAtomicDirichlet μ L)(hv:v∈londonAtomicDirichlet μ R)
    (hw:w∈londonAtomicDirichlet μ L)(hy:y∈londonAtomicDirichlet μ R)
    (hOu:londonAtomicReflection μ u= -u)(hOv:londonAtomicReflection μ v= -v)
    (hOw:londonAtomicReflection μ w= -w)(hOy:londonAtomicReflection μ y= -y)
    (P Q:LondonOddH μ hDim b)
    (hP:londonEnergyPhysicalGraph P=londonPairTensorGraph μ b u v)
    (hQ:londonEnergyPhysicalGraph Q=londonPairTensorGraph μ b w y):
    let J:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
    ⟪P,Q⟫_ℝ-(∫p:E×E,(W₁ p.1+W₂ p.2+e₁+e₂)*(J P) p*(J Q) p ∂μ.prod μ)=
      (londonNeutralBilinear μ W₁ hW₁ hδ₁ hB₁ u w-e₁*⟪u.1,w.1⟫_ℝ)*⟪v.1,y.1⟫_ℝ+
      ⟪u.1,w.1⟫_ℝ*(londonNeutralBilinear μ W₂ hW₂ hδ₂ hB₂ v y-e₂*⟪v.1,y.1⟫_ℝ):=by
  intro J
  have hLP:J P=londonL2Tensor μ u.1 v.1:=congrArg Prod.fst hP
  have hLQ:J Q=londonL2Tensor μ w.1 y.1:=congrArg Prod.fst hQ
  rw [actual_london_closed_odd_pair_tensor_bilinear μ hDim b L R hL hR u v w y hu hv hw hy hOu hOv hOw hOy P Q hP hQ,
      hLP,hLQ,actual_london_pair_tensor_shell_ledger μ W₁ W₂ hW₁ hW₂ hδ₁ hδ₂ hB₁ hB₂ e₁ e₂ u.1 v.1 w.1 y.1]
  unfold londonAtomicUnperturbedBilinear londonNeutralBilinear
  ring
#print axioms actual_london_pair_tensor_shell_ledger
#print axioms actual_london_pair_tensor_shifted_bilinear
end
end LondonLower
