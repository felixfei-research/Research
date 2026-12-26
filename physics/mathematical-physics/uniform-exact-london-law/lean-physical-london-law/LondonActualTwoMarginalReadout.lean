import LondonActualGroupTwoFactor
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] (ν:Measure A) (ω:Measure B)
  [SigmaFinite ν] [SigmaFinite ω]

/-- The product of the actual group densities has the product of
their one-coordinate marginal readouts for any bounded measurable
joint observable. This upgrades the two one-site R21 identities
to a true joint expectation by two Fubini interchanges. -/
theorem actual_london_two_marginal_readout
    (a:A→E)(b:B→E)(ha:Measurable a)(hb:Measurable b)
    (U:A→ℝ)(V:B→ℝ)(d e:E→ℝ)
    (hU:Integrable U ν)(hV:Integrable V ω)(hd:Integrable d μ)(he:Integrable e μ)
    (hReadU:∀T:E→ℝ,Measurable T→∀C:ℝ,0≤C→(∀x,|T x|≤C)→
      (∫x:A,T (a x)*U x ∂ν)=∫x:E,T x*d x ∂μ)
    (hReadV:∀T:E→ℝ,Measurable T→∀C:ℝ,0≤C→(∀x,|T x|≤C)→
      (∫x:B,T (b x)*V x ∂ω)=∫x:E,T x*e x ∂μ)
    (K:E×E→ℝ)(hK:Measurable K){C:ℝ}(hC:0≤C)(hKb:∀p,|K p|≤C):
    Integrable (fun p:A×B=>K (a p.1,b p.2)*(U p.1*V p.2)) (ν.prod ω) ∧
    (∫p:A×B,K (a p.1,b p.2)*(U p.1*V p.2) ∂ν.prod ω)=
      ∫p:E×E,K p*(d p.1*e p.2) ∂μ.prod μ:=by
  let I1:=fun p:A×B=>K (a p.1,b p.2)*(U p.1*V p.2)
  let I2:=fun p:E×B=>K (p.1,b p.2)*(d p.1*V p.2)
  let I3:=fun p:E×E=>K p*(d p.1*e p.2)
  have hK1:Measurable (fun p:A×B=>K (a p.1,b p.2)):=hK.comp ((ha.comp measurable_fst).prodMk (hb.comp measurable_snd))
  have hK2:Measurable (fun p:E×B=>K (p.1,b p.2)):=hK.comp (measurable_fst.prodMk (hb.comp measurable_snd))
  have hI1:Integrable I1 (ν.prod ω):=(hU.mul_prod hV).bdd_mul hK1.aestronglyMeasurable ⟨C,fun p=>by simpa [Real.norm_eq_abs] using hKb (a p.1,b p.2)⟩
  have hI2:Integrable I2 (μ.prod ω):=(hd.mul_prod hV).bdd_mul hK2.aestronglyMeasurable ⟨C,fun p=>by simpa [Real.norm_eq_abs] using hKb (p.1,b p.2)⟩
  have hI3:Integrable I3 (μ.prod μ):=(hd.mul_prod he).bdd_mul hK.aestronglyMeasurable ⟨C,fun p=>by simpa [Real.norm_eq_abs] using hKb p⟩
  refine ⟨hI1,?_⟩
  change (∫p,I1 p ∂ν.prod ω)=∫p,I3 p ∂μ.prod μ
  calc
    _=∫z:B,∫x:A,I1 (x,z) ∂ν ∂ω:=integral_prod_symm I1 hI1
    _=∫z:B,∫x:E,I2 (x,z) ∂μ ∂ω:=by
      apply integral_congr_ae;apply Eventually.of_forall
      intro z
      let T:=fun x:E=>K (x,b z)
      have hT:Measurable T:=hK.comp (measurable_id.prodMk measurable_const)
      have H:=hReadU T hT C hC (fun x=>hKb (x,b z))
      unfold I1 I2
      simp_rw [←mul_assoc,integral_mul_const]
      rw [show (fun x:A=>K (a x,b z)*U x)=(fun x=>T (a x)*U x) from rfl,
          show (fun x:E=>K (x,b z)*d x)=(fun x=>T x*d x) from rfl,H]
    _=∫p:E×B,I2 p ∂μ.prod ω:=(integral_prod_symm I2 hI2).symm
    _=∫x:E,∫z:B,I2 (x,z) ∂ω ∂μ:=integral_prod I2 hI2
    _=∫x:E,∫z:E,I3 (x,z) ∂μ ∂μ:=by
      apply integral_congr_ae;apply Eventually.of_forall
      intro x
      let T:=fun z:E=>K (x,z)
      have hT:Measurable T:=hK.comp (measurable_const.prodMk measurable_id)
      have H:=hReadV T hT C hC (fun z=>hKb (x,z))
      unfold I2 I3
      simp_rw [show ∀z:B,K (x,b z)*(d x*V z)=d x*(T (b z)*V z) from fun z=>by unfold T;ring,
        show ∀z:E,K (x,z)*(d x*e z)=d x*(T z*e z) from fun z=>by unfold T;ring,integral_const_mul,H]
    _=∫p:E×E,I3 p ∂μ.prod μ:=(integral_prod I3 hI3).symm

#print axioms actual_london_two_marginal_readout
end
end LondonLower
