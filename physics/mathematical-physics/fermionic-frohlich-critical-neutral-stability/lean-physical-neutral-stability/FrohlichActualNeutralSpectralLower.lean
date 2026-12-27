import FrohlichActualNeutralHamiltonian
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace LinearPMap
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
variable {q:ℕ}{α:ℝ}{hα:0≤α}

theorem actual_shifted_formOperator_rayleigh_generic {V H:Type*}
    [NormedAddCommGroup V][InnerProductSpace ℂ V][CompleteSpace V]
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (J:V→L[ℂ]H)(hD:DenseRange J)(k:ℝ)
    (x:(londonShiftedOperator (formOperator J hD) k).domain):
    ∃u:V,J u=(x:H)∧
      (⟪(x:H),londonShiftedOperator (formOperator J hD) k x⟫_ℂ).re=‖u‖^2-k*‖(x:H)‖^2:=by
  let A:=londonShiftedOperator (formOperator J hD) k
  obtain ⟨u,hu,Hg⟩:=(actual_shifted_formOperator_graph_generic J hD k (x:H) (A x)).1 (A.mem_graph x)
  refine ⟨u,hu,?_⟩
  have L:=congrArg Complex.re (Hg u)
  rw [hu,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at L
  have huN:(⟪u,u⟫_ℂ).re=‖u‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) u).symm
  have hxN:(⟪(x:H),(x:H)⟫_ℂ).re=‖(x:H)‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (x:H)).symm
  rw [huN,hxN] at L
  have he:(⟪(x:H),A x⟫_ℂ).re=(⟪A x,(x:H)⟫_ℂ).re:=by
    exact inner_re_symm (𝕜:=ℂ) (x:H) (A x)
  rw [he]
  exact L.symm

theorem actual_neutral_Frohlich_graph_rayleigh
    (x:(actualNeutralFrohlichHamiltonian ι q α hα).domain):
    ∃u:ActualFockEnergy ι q α hα,actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα) u=(x:ActualPhysicalFock ι q)∧
      (⟪(x:ActualPhysicalFock ι q),actualNeutralFrohlichHamiltonian ι q α hα x⟫_ℂ).re=
        physicalClosedOriginalForm (actualFreeFockRead u.free) (actual_free_fock_read_domain u.free) α hα:=by
  let J:=actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)
  obtain ⟨u,hu,hE⟩:=actual_shifted_formOperator_rayleigh_generic J actual_frohlich_form_embedding_dense (actualFrohlichShift ι α) x
  refine ⟨u,hu,?_⟩
  have hM:‖(x:ActualPhysicalFock ι q)‖^2=physicalFockGraphMass (actualFreeFockRead u.free):=by
    rw [←hu]
    exact actual_frohlich_form_norm_mass u
  rw [actual_energy_norm_sq,hM] at hE
  exact hE

theorem actual_neutral_Frohlich_operator_energy_lower (hq:0<q)(hαp:0<α)
    (x:(actualNeutralFrohlichHamiltonian ι q α hα).domain):
    ∃g:∀n,PhysicalSectorGraph ι q n, ∃hg:g∈physicalFockFormDomain ι q,
      physicalFockGraphMass g=‖(x:ActualPhysicalFock ι q)‖^2∧
      (1/2:ℝ)*physicalFockGraphKinetic g-
        fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)*‖(x:ActualPhysicalFock ι q)‖^2
      ≤ (⟪(x:ActualPhysicalFock ι q),actualNeutralFrohlichHamiltonian ι q α hα x⟫_ℂ).re:=by
  obtain ⟨u,hu,hE⟩:=actual_neutral_Frohlich_graph_rayleigh (α:=α) (hα:=hα) x
  let g:=actualFreeFockRead u.free
  let hg:=actual_free_fock_read_domain u.free
  have hmass:physicalFockGraphMass g=‖(x:ActualPhysicalFock ι q)‖^2:=by
    rw [←actual_frohlich_form_norm_mass u,hu]
  refine ⟨g,hg,hmass,?_⟩
  rw [hE,←hmass]
  exact actual_complex_neutral_frohlich_full_graph_domain g hg Fintype.card_pos actualOrdinarySpinLTConstant α
    actual_ordinary_spin_LT_constant_pos hq hαp (fun n σ=>actual_ordinary_mixed_spin_LT hq)

theorem actual_neutral_Frohlich_real_spectrum_lower (hq:0<q)(hαp:0<α):
    -(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ))∈
      lowerBounds (londonRealSpectrum (actualNeutralFrohlichHamiltonian ι q α hα)):=by
  let c:=fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)
  intro r hr
  by_contra! h
  apply hr
  apply real_resolvent_below_form_lower _ actual_neutral_Frohlich_selfadjoint h
  intro x
  obtain ⟨g,hg,hm,hE⟩:=actual_neutral_Frohlich_operator_energy_lower (hα:=hα) hq hαp x
  have hK:0≤physicalFockGraphKinetic g:=tsum_nonneg (fun _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  change -c*‖(x:ActualPhysicalFock ι q)‖^2≤_
  change (1/2:ℝ)*physicalFockGraphKinetic g-c*‖(x:ActualPhysicalFock ι q)‖^2≤_ at hE
  linarith only [hE,hK]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_neutral_Frohlich_operator_energy_lower
#print axioms NeutralFrohlichFock.actual_neutral_Frohlich_real_spectrum_lower
