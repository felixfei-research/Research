import SemidiskActualNormalTrace
import SemidiskWeakInjective
noncomputable section
open Set Filter MeasureTheory EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 1500000

/-- The inward Sobolev normal trace of a weak Dirichlet eigenfunction,
defined by its physical Green pairing. -/
def IsInwardSobolevTrace {Ω:Set Point} (u:H10 Ω) (g:Point→ℝ):Prop :=
  LocallyIntegrable g (euclideanBoundaryMeasure Ω) ∧
  ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
    (∫ p,g p*φ p ∂euclideanBoundaryMeasure Ω)=
      firstLambda Ω*(∫ p,mass Ω u p*φ p)-
      ∑ i:Fin 2,∫ p,(endoGradComponent i (grad Ω u)) p*fderiv ℝ φ p (axis i)

theorem actual_sobolev_normal_trace {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u):
    IsInwardSobolevTrace u (actualNormalFlux ho hb hN hconv u hu) := by
  let g:=actualNormalFlux ho hb hN hconv u hu
  let σ:=euclideanBoundaryMeasure Ω
  letI:IsFiniteMeasure σ:=actual_boundary_measure_finite ho hb hN hconv
  obtain ⟨hm,hpos,⟨B,hB,hBound⟩,hGreen⟩:=actualNormalFlux_spec ho hb hN hconv u hu
  have hI:Integrable g σ:=by
    apply Integrable.mono' (integrable_const B) hm.aestronglyMeasurable
    filter_upwards [hBound] with p hp
    simpa [Real.norm_eq_abs,abs_of_nonneg (hpos p)] using hp
  refine ⟨hI.locallyIntegrable,?_⟩
  intro φ hφ hc
  rw [hGreen φ hφ hc]
  have hφLp:MemLp φ 2 volume:=hφ.continuous.memLp_of_hasCompactSupport hc
  have hIφ:Integrable (fun p=>mass Ω u p*φ p):=(Lp.memLp (mass Ω u)).integrable_mul hφLp
  have hD(i:Fin 2):Integrable (fun p=>mass Ω u p*fderiv ℝ (fun z=>fderiv ℝ φ z (axis i)) p (axis i)):=
    (Lp.memLp (mass Ω u)).integrable_mul (q:=2) ((contDiff_partial (contDiff_partial hφ i) i).continuous.memLp_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)))
  have hWeak(i:Fin 2):(∫ z,mass Ω u z*fderiv ℝ (fun p=>fderiv ℝ φ p (axis i)) z (axis i))=
    -(∫ z,(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i)):=by
    have H:=weakJet_integral Ω u _ (contDiff_partial hφ i) (hc.fderiv_apply ℝ (axis i)) i
    linarith
  have hEq:(fun p=>mass Ω u p*(planarLaplacian φ p+firstLambda Ω*φ p))=
    (fun p=>(∑i:Fin 2,mass Ω u p*fderiv ℝ (fun z=>fderiv ℝ φ z (axis i)) p (axis i))+
    firstLambda Ω*(mass Ω u p*φ p)):=by
    funext p
    simp only [planarLaplacian,Pi.add_apply,mul_add,Finset.mul_sum]
    ring
  rw [hEq,integral_add (integrable_finset_sum Finset.univ (fun i _=>hD i)) (hIφ.const_mul _),integral_const_mul,
    integral_finset_sum Finset.univ (fun i _=>hD i)]
  simp_rw [hWeak]
  rw [Finset.sum_neg_distrib]
  ring

theorem actual_sobolev_trace_unique {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) {g:Point→ℝ} (hg:IsInwardSobolevTrace u g):
    g=ᵐ[euclideanBoundaryMeasure Ω] actualNormalFlux ho hb hN hconv u hu := by
  have h:=actual_sobolev_normal_trace ho hb hN hconv u hu
  apply ae_eq_of_integral_contDiff_smul_eq hg.1 h.1
  intro φ hφ hc
  simpa only [smul_eq_mul,mul_comm] using (hg.2 φ hφ hc).trans (h.2 φ hφ hc).symm

#print axioms actual_sobolev_normal_trace
#print axioms actual_sobolev_trace_unique
end SemidiskPhysical
