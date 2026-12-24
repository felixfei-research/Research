import LiebActualSingletonDirichletRoot

/-! Physical head marginal of a zero-extended many-particle H¹₀ field now
produces the actual supported root approximation used by the filler,
not just a weak derivative identity. Its actual mass and kinetic bounds
and all strong graph coordinates match the original Hilbert norm map. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)

theorem actual_full_head_marginal_Dirichlet_root (Ω : Set E)
    (F : ActualFullSobolevField (volume : Measure Y) d H)
    (hs : ∀ n,∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,∀ y : Y,
      F.approx n (x,y)=0 ∧ ∀ j,F.approxJet j n (x,y)=0) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] F.rootDensity ∧ (∀ j,A.df j=ᵐ[volume] F.rootDensityJet j) ∧
      (∫ x,(A.f x)^2)=∫ p,‖F.value p‖^2 ∂(volume : Measure E).prod (volume : Measure Y) ∧
      (∑ j,∫ x,(A.df j x)^2)≤∑ j,∫ p,‖F.jet j p‖^2 ∂(volume : Measure E).prod (volume : Measure Y) := by
  let Q := actualHeadFibreConfigApprox Ω F hs
  have hQ := actual_head_fibre_config_supported Ω F hs
  have h := actual_config_Dirichlet_Hilbert_norm _ Q hQ
  obtain ⟨G,hv,hw,hG⟩ := h
  obtain ⟨A,hA,haf,had⟩ := actual_singleton_Dirichlet_root Ω G hG
  have hf : A.f=ᵐ[volume] F.rootDensity := by
    filter_upwards [haf,(actual_full_Sobolev_field_marginal_fibre volume F 0).1] with x hx hy
    rw [hx,hv,hy]
    change ‖F.fibre (actualSingletonParticleEquiv d ((actualSingletonParticleEquiv d).symm x))‖=_
    rw [MeasurableEquiv.apply_symm_apply]
  have hd j : A.df j=ᵐ[volume] F.rootDensityJet j := by
    filter_upwards [had j,(actual_full_Sobolev_field_marginal_fibre volume F j).2] with x hx hy
    rw [hx,hw,hy]
    change inner ℝ (actualHilbertDirection (F.fibre (actualSingletonParticleEquiv d ((actualSingletonParticleEquiv d).symm x))))
      (F.fibreJet j (actualSingletonParticleEquiv d ((actualSingletonParticleEquiv d).symm x)))=_
    rw [MeasurableEquiv.apply_symm_apply]
  have hMass := (actual_full_Sobolev_field_weak_graph volume F).2.2.1
  have hEn := (actual_full_Sobolev_field_weak_graph volume F).2.2.2.1
  refine ⟨A,hA,hf,hd,?_,?_⟩
  · exact (integral_congr_ae (hf.mono (fun x hx=>congrArg (fun y : ℝ=>y^2) hx))).trans hMass
  · have he j : (∫ x,(A.df j x)^2)=∫ x,(F.rootDensityJet j x)^2 :=
      integral_congr_ae ((hd j).mono (fun x hx=>congrArg (fun y : ℝ=>y^2) hx))
    simpa only [he] using hEn

theorem actual_physical_head_marginal_Dirichlet_root (Ω : Set E)
    (F : ActualPhysicalConfigApprox N d H)
    (hF : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      (∀ᵐ x ∂volume,(A.f x)^2=∫ y : Y,‖F.value (Fin.cons x y)‖^2) ∧
      (∫ x,(A.f x)^2)=∫ p,‖F.value p‖^2 ∧
      (∑ j,∫ x,(A.df j x)^2)≤∑ j,∫ p,‖F.jet (0,j) p‖^2 := by
  let R := F.headField
  obtain ⟨A,hA,hf,hd,hm,hE⟩ := actual_full_head_marginal_Dirichlet_root Ω R (actual_head_field_domain_support Ω F hF)
  let e := actualPhysicalConsSplit N d
  have hp := actual_physical_cons_split_measure N d
  refine ⟨A,hA,?_,?_,?_⟩
  · filter_upwards [hf] with x hx
    rw [hx]
    change (Real.sqrt (∫ y : Y,‖F.value (e (x,y))‖^2))^2 =_
    rw [Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [actual_physical_cons_split_apply]
  · exact hm.trans (hp.integral_comp e.measurableEmbedding (fun x=>‖F.value x‖^2))
  · have he j : (∫ p,‖R.jet j p‖^2 ∂(volume : Measure E).prod (volume : Measure Y))=
        ∫ p,‖F.jet (0,j) p‖^2 :=
      hp.integral_comp e.measurableEmbedding (fun x=>‖F.jet (0,j) x‖^2)
    simpa only [he] using hE

#print axioms actual_full_head_marginal_Dirichlet_root
#print axioms actual_physical_head_marginal_Dirichlet_root
end LiebFiniteSpinSewing
