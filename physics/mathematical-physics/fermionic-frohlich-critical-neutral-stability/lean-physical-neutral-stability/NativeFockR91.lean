import NativeFockR90

/-! Actual weak electronic integration by parts across the complete
configuration space, including moving nearest radii. For finite Fock
states the last term is the actual two-sector cross field pairing. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def shortMomentDeriv (φ:(ι→PhysSpace)×PhysSpace→ℝ) (c0 α:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):ℝ :=
  let r:=actualRadiusPath X i i (physBasis l) c0 α
  deriv (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l)
    (particleCoordinateMove X i (physBasis l) t i) y*φ (particleCoordinateMove X i (physBasis l) t,y)) 0

theorem physical_short_moment_integrated_derivative (φ:(ι→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι)(l:Fin 3):
    Integrable (shortMomentDeriv φ c0 α i l) (particleVolume ι) ∧
      (∫ X,shortMomentDeriv φ c0 α i l X ∂particleVolume ι)=0 := by
  obtain ⟨L,hL⟩:=actual_short_moment_lipschitz φ hφ hc c0 α hc0 hα i l
  have hd:=actual_short_moment_deriv_ae φ hφ hc c0 α hc0 hα i l
  exact compact_lipschitz_directional_IBP _ _ _ _ L hL
      (actual_short_moment_compact φ hc c0 α i l) hd

def shortHActual (c0 α:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):PhysSpace→ℝ :=
  scaledShortProfile (physicalRadius c0 α i X) (physicalRadius c0 α i X)⁻¹ (fixedRadialH l) (X i)

def shortSActual (c0 α:ℝ)(i:ι)(X:ι→PhysSpace):PhysSpace→ℝ :=
  scaledShortProfile (physicalRadius c0 α i X) (((physicalRadius c0 α i X)⁻¹)^2) fixedRadialShort (X i)

def shortDActual (c0 α:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):PhysSpace→ℝ :=
  scaledShortProfile (physicalRadius c0 α i X) (((physicalRadius c0 α i X)⁻¹)^2) (fixedRadialD l) (X i)

def localShortIBP (φ:(ι→PhysSpace)×PhysSpace→ℝ) (c0 α:ℝ)(i:ι)(X:ι→PhysSpace):ℝ :=
  -(∫ y,φ (X,y)*shortSActual c0 α i X y)+
  (∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*(∫ y,shortDActual c0 α i l X y*φ (X,y)))+
  (∑ l:Fin 3,∫ y,shortHActual c0 α i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0))

theorem actual_short_IBP_integrated (φ:(ι→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι):
    Integrable (localShortIBP φ c0 α i) (particleVolume ι) ∧
      (∫ X,localShortIBP φ c0 α i X ∂particleVolume ι)=0 := by
  have h (l : Fin 3):=physical_short_moment_integrated_derivative φ hφ hc c0 α hc0 hα i l
  have he:(fun X=>∑ l:Fin 3,shortMomentDeriv φ c0 α i l X)=ᵐ[particleVolume ι] localShortIBP φ c0 α i := by
    filter_upwards [actual_electronic_short_weak_product_ae φ hφ hc c0 α hc0 hα] with X hx
    exact hx i
  have hInt:Integrable (fun X=>∑ l:Fin 3,shortMomentDeriv φ c0 α i l X) (particleVolume ι):=
    integrable_finset_sum _ (fun l _=>(h l).1)
  refine ⟨hInt.congr he,?_⟩
  rw [←integral_congr_ae he,integral_finset_sum _ (fun l _=>(h l).1)]
  simp_rw [(fun l=>(h l).2)]
  simp

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem shortHActual_memLp (x:ι→PhysSpace)(hx:Function.Injective x)(c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι)(l:Fin 3):
    MemLp (shortHActual c0 α i l x) 2 volume := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  have hHm : Measurable (fixedRadialH l) := unit_radial_H_measurable _ hχ l
  have hHI : Integrable (fun y=>‖fixedRadialH l y‖^2) volume :=
    unit_radial_H_sq_integrable _ hχ hright hχb l
  have hR : 0 < physicalRadius c0 α i x:=actual_short_frame_radius_pos x hx c0 α hc0 hα i
  have hm : Measurable (shortHActual c0 α i l x) := by
    unfold shortHActual scaledShortProfile
    exact (hHm.comp (by fun_prop)).const_mul _
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
      (actual_scaled_profile_sq_integrable _ _ hR _ hHI _)

def finiteLocalShortIBP (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (c0 α:ℝ)(i:ι)(X:ι→PhysSpace):ℝ :=
  -(∫ y,finiteDensityJoint K ψ (X,y)*shortSActual c0 α i X y)+
  (∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
    (∫ y,shortDActual c0 α i l X y*finiteDensityJoint K ψ (X,y)))+
  (∑ l:Fin 3,2*physical_pairing K (shortHActual c0 α i l X) 0
    (fun n=>jointPartial (ψ n) X (electronicDirection i (physBasis l))) (fun n z=>ψ n (X,z)))

theorem actual_fock_short_IBP_integrated (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι):
    Integrable (finiteLocalShortIBP K ψ c0 α i) (particleVolume ι) ∧
    (∫ X,finiteLocalShortIBP K ψ c0 α i X ∂particleVolume ι)=0 := by
  have hd:=actual_finite_joint_density_C1 K ψ hs hc
  have hI:=actual_short_IBP_integrated (finiteDensityJoint K ψ) hd.1 hd.2 c0 α hc0 hα i
  have he:localShortIBP (finiteDensityJoint K ψ) c0 α i =ᵐ[particleVolume ι] finiteLocalShortIBP K ψ c0 α i := by
    filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX
    unfold localShortIBP finiteLocalShortIBP
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact actual_smeared_density_electronic_derivative K ψ hs hc hB X (electronicDirection i (physBasis l))
        (shortHActual c0 α i l X) (shortHActual_memLp X hX.1 c0 α hc0 hα i l)
  exact ⟨hI.1.congr he,(integral_congr_ae he).symm.trans hI.2⟩

end NeutralFrohlichFock
