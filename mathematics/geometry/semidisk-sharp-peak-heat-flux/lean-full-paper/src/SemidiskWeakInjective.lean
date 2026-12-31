import SemidiskWeakPhysicalGraph
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem weakJet_integral (Ω : Set Point) (u : H10 Ω) (φ : Point→ℝ)
    (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (i : Fin 2) :
    (∫ z,mass Ω u z*fderiv ℝ φ z (axis i))+
      (∫ z,(endoGradComponent i (grad Ω u)) z*φ z)=0 := by
  have H:=weakJetTest_closed (graphToProduct Ω u) u.property φ hφ hc i
  change ⟪testPartial φ hφ hc i,mass Ω u⟫_ℝ+
    ⟪testMass φ hφ hc,endoGradComponent i (grad Ω u)⟫_ℝ=0 at H
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at H
  have hφ0:(testMass φ hφ hc : Point→ℝ)=ᵐ[(volume:Measure Point)] φ :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp
  have hφ1:(testPartial φ hφ hc i : Point→ℝ)=ᵐ[(volume:Measure Point)] (fun z=>fderiv ℝ φ z (axis i)) :=
    ((endo_rect_actual_partial_cont (hφ.of_le (by simp)) (axis i)).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (axis i))).coeFn_toLp
  have he0 : (∫ z,⟪testPartial φ hφ hc i z,mass Ω u z⟫_ℝ)=
      ∫ z,mass Ω u z*fderiv ℝ φ z (axis i) := by
    apply integral_congr_ae
    filter_upwards [hφ1] with z hz
    rw [hz];rfl
  have he1 : (∫ z,⟪testMass φ hφ hc z,(endoGradComponent i (grad Ω u)) z⟫_ℝ)=
      ∫ z,(endoGradComponent i (grad Ω u)) z*φ z := by
    apply integral_congr_ae
    filter_upwards [hφ0] with z hz
    rw [hz];rfl
  rw [he0,he1] at H
  exact H

theorem mass_injective (Ω : Set Point) : Function.Injective (mass Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h0
  have hcomp (i : Fin 2) : endoGradComponent i (grad Ω u)=0 := by
    let f:PlaneMass:=endoGradComponent i (grad Ω u)
    have hloc:LocallyIntegrableOn (fun z=>f z) (univ:Set Point) volume :=
      ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have H:=isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      (fun φ hφ hc hs=>by
        have hh:=weakJet_integral Ω u φ hφ hc i
        rw [h0] at hh
        have hzero : (∫ z,(0:PlaneMass) z*fderiv ℝ φ z (axis i))=0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume:Measure Point)] with z hz
          rw [hz];simp
        rw [hzero,zero_add] at hh
        change (∫ z,φ z*f z)=0
        simpa [f,mul_comm] using hh)
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [H] with z hz; exact hz (mem_univ _)
  have hgrad:grad Ω u=0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have H : ∀ᵐ z ∂(volume:Measure Point),∀ i : Fin 2,(endoGradComponent i (grad Ω u)) z=0 := by
      rw [ae_all_iff]
      intro i
      exact (Lp.eq_zero_iff_ae_eq_zero).mp (hcomp i)
    have he : ∀ᵐ z ∂(volume:Measure Point),∀ i : Fin 2,(endoGradComponent i (grad Ω u)) z=(grad Ω u z) i := by
      rw [ae_all_iff]; intro i; exact (EuclideanSpace.proj (𝕜:=ℝ) i).coeFn_compLpL _
    filter_upwards [H,he] with z hz he
    ext i; rw [←he i,hz i];rfl
  have hn:=graph_norm Ω u
  rw [h0,hgrad,norm_zero,norm_zero] at hn
  norm_num at hn
  exact hn

#print axioms weakJet_integral
#print axioms mass_injective
end SemidiskPhysical
