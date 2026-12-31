import SteklovBoundaryFiniteProbes
import SteklovEnergyHilbert
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_trace_poly_linearIndependent (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n=>
      (steklov_trace_cont_memLp K (steklov_probe_poly_smooth (steklovProbePoint K c) i).continuous).toLp
        (steklovProbePoly (steklovProbePoint K c) i)) := by
  classical
  let p:=steklovProbePoint K c (n:=n)
  let f:=steklovProbePoly p
  let hF (i : Fin n):=steklov_trace_cont_memLp K (steklov_probe_poly_smooth p i).continuous
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let G (z : Plane):=∑ i, a i*f i z
  have hG : Continuous G:=continuous_finset_sum _ fun i _=>continuous_const.mul (steklov_probe_poly_smooth p i).continuous
  have hSum : (steklov_trace_cont_memLp K hG).toLp G=∑ i,a i • (hF i).toLp (f i) := by
    have E (S : Finset (Fin n)) : ∀ (hS : MemLp (fun z=>∑ i∈S,a i*f i z) 2 (steklovBoundaryVolume K)),
        hS.toLp (fun z=>∑ i∈S,a i*f i z)=∑ i∈S,a i • (hF i).toLp (f i) := by
      induction S using Finset.induction_on with
      | empty => intro hS; simp only [Finset.sum_empty];rfl
      | @insert i S hi IH =>
        intro hS
        let H : MemLp (fun z=>∑ k∈S,a k*f k z) 2 (steklovBoundaryVolume K) :=
          steklov_trace_cont_memLp K (continuous_finset_sum _ fun k _=>continuous_const.mul (steklov_probe_poly_smooth p k).continuous)
        rw [Finset.sum_insert hi,←IH H,←MemLp.toLp_const_smul,←MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact ae_of_all _ (fun z=>by simp [Finset.sum_insert hi,smul_eq_mul])
    exact E Finset.univ _
  have hZero : (steklov_trace_cont_memLp K hG).toLp G=0:=hSum.trans ha
  have hAE : G=ᵐ[steklovBoundaryVolume K] 0 := by
    have H := (steklov_trace_cont_memLp K hG).coeFn_toLp
    rw [hZero] at H
    exact H.symm.trans (Lp.coeFn_zero ℝ 2 (steklovBoundaryVolume K))
  have H := steklov_trace_ae_zero_chart K hc hG hAE 0 (steklov_probe_param_inside j)
  change G (p j)=0 at H
  have hEval : G (p j)=a j := by
    unfold G
    simp only [f,steklov_probe_poly_eval p (steklov_probePoint_injective K hc n)]
    simp [mul_ite]
  rwa [hEval] at H
#print axioms steklov_trace_poly_linearIndependent
end SharpSteklov
