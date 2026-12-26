import ScottCoulombRelativeHardy

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators LinearPMap
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*} [Fintype ι]
local notation "L" => Lp V 2 (μ.prod (volume:Measure Space))

theorem actual_coulomb_term_infinitesimal (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)
    (c:Ω→Space)(hc:Measurable c)(h:∀ u:A.domain,CoulombCoordinateGraph μ A J u)
    (u:A.domain){ε:ℝ}(hε:0<ε):
    ‖actualCoulombTerm μ A J c hc h u‖≤ε*‖A u‖+ε⁻¹*‖(u:H)‖:=by
  have hsq:=actual_coulomb_term_relative_sq μ A J c hc h u
  have hsq2:4*(‖(u:H)‖*‖A u‖)≤(ε*‖A u‖+ε⁻¹*‖(u:H)‖)^2:=by
    have h1:(ε*‖A u‖)*(ε⁻¹*‖(u:H)‖)=‖(u:H)‖*‖A u‖:=by
      field_simp [hε.ne']
    nlinarith only [sq_nonneg (ε*‖A u‖-ε⁻¹*‖(u:H)‖),h1]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsq.trans hsq2)

def finiteCoulombPotential (A:H→ₗ.[ℂ] H)(J:ι→H≃ₗᵢ[ℂ] L)(c:ι→Ω→Space)
    (hc:∀ j,Measurable (c j))(h:∀ j u,CoulombCoordinateGraph μ A (J j) u)(z:ι→ℝ):
    A.domain→ₗ[ℂ] H := ∑ j,(z j:ℂ) • actualCoulombTerm μ A (J j) (c j) (hc j) (h j)

theorem finite_coulomb_potential_symmetric
    (A:H→ₗ.[ℂ] H)(J:ι→H≃ₗᵢ[ℂ] L)(c:ι→Ω→Space)
    (hc:∀ j,Measurable (c j))(h:∀ j u,CoulombCoordinateGraph μ A (J j) u)(z:ι→ℝ)
    (u v:A.domain):
    ⟪finiteCoulombPotential μ A J c hc h z u,(v:H)⟫_ℂ=
    ⟪(u:H),finiteCoulombPotential μ A J c hc h z v⟫_ℂ:=by
  classical
  unfold finiteCoulombPotential
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact coulomb_weight_symmetric μ A (J j) (actualHardyWeight 0 (c j)) _ u v

theorem finite_coulomb_relative_bound
    (A:H→ₗ.[ℂ] H)(J:ι→H≃ₗᵢ[ℂ] L)(c:ι→Ω→Space)
    (hc:∀ j,Measurable (c j))(h:∀ j u,CoulombCoordinateGraph μ A (J j) u)(z:ι→ℝ)
    (u:A.domain){ε:ℝ}(hε:0<ε):
    ‖finiteCoulombPotential μ A J c hc h z u‖≤
      ((∑ j,|z j|)*ε)*‖A u‖+((∑ j,|z j|)*ε⁻¹)*‖(u:H)‖:=by
  classical
  unfold finiteCoulombPotential
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  calc
    _≤∑ j,‖(z j:ℂ) • actualCoulombTerm μ A (J j) (c j) (hc j) (h j) u‖:=norm_sum_le _ _
    _≤∑ j,|z j| *(ε*‖A u‖+ε⁻¹*‖(u:H)‖):=by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (actual_coulomb_term_infinitesimal μ A _ _ _ _ u hε) (abs_nonneg _)
    _=_:=by rw [←Finset.sum_mul];ring

/-- Actual finite signed Coulomb perturbation of the supplied kinetic
self-adjoint operator. Every interaction multiplier is constructed via
the proved moving-center Hardy inequality on its coordinate graph.
No Coulomb-domain membership or relative-bound hypothesis is needed.
The free kinetic realization and its individual coordinate graph decomposition
remain the supplied physical inputs. -/
theorem actual_finite_coulomb_hamiltonian_selfadjoint
    (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (J:ι→H≃ₗᵢ[ℂ] L)(c:ι→Ω→Space)(hc:∀ j,Measurable (c j))
    (h:∀ j u,CoulombCoordinateGraph μ A (J j) u)(z:ι→ℝ):
    IsSelfAdjoint (spectatorPerturbation A (finiteCoulombPotential μ A J c hc h z)):=by
  let C:ℝ:=∑ j,|z j|
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  let ε:ℝ:=(2*(C+1))⁻¹
  have hε:0<ε:=by dsimp [ε];positivity
  have ha:0≤C*ε:=mul_nonneg hC hε.le
  have ha1:C*ε<1:=by
    dsimp [ε]
    rw [←div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  exact actual_kato_rellich_positive_base A hA hpos _ (finite_coulomb_potential_symmetric μ A J c hc h z)
    ha ha1 (mul_nonneg hC (inv_nonneg.mpr hε.le))
    (fun u=>finite_coulomb_relative_bound μ A J c hc h z u hε)

end
end ScottFourier
#print axioms ScottFourier.actual_coulomb_term_infinitesimal
#print axioms ScottFourier.finite_coulomb_potential_symmetric
#print axioms ScottFourier.finite_coulomb_relative_bound
#print axioms ScottFourier.actual_finite_coulomb_hamiltonian_selfadjoint
