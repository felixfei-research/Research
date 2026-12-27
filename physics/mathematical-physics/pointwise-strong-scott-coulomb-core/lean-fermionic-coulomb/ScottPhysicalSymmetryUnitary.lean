import ScottCartesianCoulombHamiltonian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate Topology
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1800000

def physicalOrthogonalUnitary (e:Space d≃ₗᵢ[ℝ] Space d):L≃ₗᵢ[ℂ] L:=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving)
    (measure_equiv_lp_surj e.toMeasurableEquiv e.measurePreserving)

theorem physical_orthogonal_unitary_ae (e:Space d≃ₗᵢ[ℝ] Space d)(u:L):
    physicalOrthogonalUnitary e u=ᵐ[volume] (fun x=>u (e x)) :=
  Lp.coeFn_compMeasurePreserving u e.measurePreserving

def physicalSpinIsometry (S:H≃ₗᵢ[ℂ] H):L→ₗᵢ[ℂ] L where
  toLinearMap:=S.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 volume
  norm_map' u:=by
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [S.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' u] with x hx
    change ‖(S.toContinuousLinearEquiv.toContinuousLinearMap.compLp u) x‖=‖u x‖
    rw [hx]
    exact S.norm_map _

theorem physical_spin_isometry_ae (S:H≃ₗᵢ[ℂ] H)(u:L):
    physicalSpinIsometry S u=ᵐ[volume] (fun x=>S (u x)):=
  S.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' u

theorem physical_spin_surjective (S:H≃ₗᵢ[ℂ] H):Function.Surjective (physicalSpinIsometry (d:=d) S):=by
  intro u
  refine ⟨physicalSpinIsometry S.symm u,?_⟩
  apply Lp.ext
  filter_upwards [physical_spin_isometry_ae S (physicalSpinIsometry S.symm u),
    physical_spin_isometry_ae S.symm u] with x h1 h2
  rw [h1,h2,S.apply_symm_apply]

def physicalSpinUnitary (S:H≃ₗᵢ[ℂ] H):L≃ₗᵢ[ℂ] L:=
  LinearIsometryEquiv.ofSurjective (physicalSpinIsometry S) (physical_spin_surjective S)

theorem physical_spin_unitary_ae (S:H≃ₗᵢ[ℂ] H)(u:L):
    physicalSpinUnitary S u=ᵐ[volume] (fun x=>S (u x)):=
  physical_spin_isometry_ae S u

theorem full_fourier_integrable_ae (u:L)(hu:Integrable (u:Space d→H) volume):
    actualFourierUnitary u=ᵐ[volume] 𝓕 (u:Space d→H):=by
  let v:l1l2Domain (H:=H) (d:=d):=⟨u,hu⟩
  change fullFourierCLM (v:L)=ᵐ[volume] 𝓕 (v:L)
  rw [full_fourier_on_dense]
  exact MemLp.coeFn_toLp (actual_hilbert_plancherel (v:L) v.prop (Lp.memLp _)).1

theorem fourier_ae_congr {f g:Space d→H}(h:f=ᵐ[volume] g)(k:Space d):
    𝓕 f k=𝓕 g k:=by
  rw [canonicalFourier_eq,canonicalFourier_eq]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem physical_orthogonal_fourier_commute (e:Space d≃ₗᵢ[ℝ] Space d)(u:L):
    actualFourierUnitary (physicalOrthogonalUnitary e u)=
      physicalOrthogonalUnitary e (actualFourierUnitary u):=by
  let U:=physicalOrthogonalUnitary (H:=H) e
  let F:=actualFourierUnitary (H:=H) (d:=d)
  refine DenseRange.induction_on (e:=fun v:l1l2Domain (H:=H) (d:=d)=>(v:L))
    l1l2_dense.denseRange_val (p:=fun v:L=>F (U v)=U (F v)) u ?_ ?_
  · exact isClosed_eq (F.continuous.comp U.continuous) (U.continuous.comp F.continuous)
  · intro v
    have hv:Integrable ((v:L):Space d→H) volume:=v.prop
    have h1:Integrable (U (v:L):Space d→H) volume:=
      ((e.measurePreserving.integrable_comp_emb e.toMeasurableEquiv.measurableEmbedding).2 hv).congr (physical_orthogonal_unitary_ae e (v:L)).symm
    apply Lp.ext
    filter_upwards [full_fourier_integrable_ae (U (v:L)) h1,
      physical_orthogonal_unitary_ae e (F (v:L)),
      e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (full_fourier_integrable_ae (v:L) hv)] with k ha hb hc
    change F (U (v:L)) k=U (F (v:L)) k
    change F (v:L) (e k)=𝓕 (v:L) (e k) at hc
    rw [ha,hb,hc]
    exact (fourier_ae_congr (physical_orthogonal_unitary_ae e (v:L)) k).trans
      (Real.fourierIntegral_comp_linearIsometry e (v:L) k)

theorem physical_spin_fourier_commute (S:H≃ₗᵢ[ℂ] H)(u:L):
    actualFourierUnitary (physicalSpinUnitary S u)=
      physicalSpinUnitary S (actualFourierUnitary u):=by
  let U:=physicalSpinUnitary (d:=d) S
  let F:=actualFourierUnitary (H:=H) (d:=d)
  refine DenseRange.induction_on (e:=fun v:l1l2Domain (H:=H) (d:=d)=>(v:L))
    l1l2_dense.denseRange_val (p:=fun v:L=>F (U v)=U (F v)) u ?_ ?_
  · exact isClosed_eq (F.continuous.comp U.continuous) (U.continuous.comp F.continuous)
  · intro v
    have hv:Integrable ((v:L):Space d→H) volume:=v.prop
    have h1:Integrable (U (v:L):Space d→H) volume:=
      (S.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hv).congr
        (physical_spin_unitary_ae S (v:L)).symm
    apply Lp.ext
    filter_upwards [full_fourier_integrable_ae (U (v:L)) h1,
      physical_spin_unitary_ae S (F (v:L)),full_fourier_integrable_ae (v:L) hv] with k ha hb hc
    change F (U (v:L)) k=U (F (v:L)) k
    rw [ha,hb,hc]
    refine (fourier_ae_congr (physical_spin_unitary_ae S (v:L)) k).trans ?_
    rw [canonicalFourier_eq,canonicalFourier_eq]
    simp_rw [←S.map_smul]
    exact S.toLinearIsometry.integral_comp_comm _

end
end ScottKinetic
#print axioms ScottKinetic.physical_orthogonal_unitary_ae
#print axioms ScottKinetic.physical_spin_unitary_ae
#print axioms ScottKinetic.physical_orthogonal_fourier_commute
#print axioms ScottKinetic.physical_spin_fourier_commute
