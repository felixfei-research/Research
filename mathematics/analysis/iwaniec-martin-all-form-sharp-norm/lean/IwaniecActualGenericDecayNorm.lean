import IwaniecActualGenericCutoffPowerLimit

/-! Actual Euclidean polynomial-decay transference for coefficient-generic
finite-dimensional Hilbert CAR. The joint complex realification follows
through the same dominated limit, without separate real-imaginary loss. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
local notation "N" => ((n+1:ℕ):ℝ)

theorem literal_euclidean_decaying_CAR_primitive_norm
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (F G : ActualEuclideanC1Test d U)
    (C D E H : ℝ) (hC : 0≤C) (hD : 0≤D) (hE : 0≤E) (hH : 0≤H)
    (hF : ∀ x,‖F.value x‖≤C*(1+‖x‖)^(1-N))
    (hG : ∀ x,‖G.value x‖≤E*(1+‖x‖)^(1-N))
    (hX : ∀ x,‖actualEuclideanExteriorContinuous B F x‖≤D*(1+‖x‖)^(-N))
    (hY : ∀ x,‖actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G x‖≤H*(1+‖x‖)^(-N))
    (p : ℝ) (hp : 2<p) :
    let X := actualEuclideanExteriorContinuous B F
    let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  let Fk (k : ℕ) := actualCutoffPrimitive F (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  let Gk (k : ℕ) := actualCutoffPrimitive G (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  let X := actualEuclideanExteriorContinuous B F
  let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
  let Xk (k : ℕ) := actualEuclideanExteriorContinuous B (Fk k)
  let Yk (k : ℕ) := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) (Gk k)
  have h1 := actual_generic_cutoff_pair_power_limit B F G C D E H hC hD hE hH hF hG hX hY 1 p (by norm_num) hp
  have h2 := actual_generic_cutoff_pair_power_limit B F G C D E H hC hD hE hH hF hG hX hY (-1) p (by norm_num) hp
  dsimp only at h1 h2
  simp only [one_smul] at h1
  simp only [neg_smul,one_smul,←sub_eq_add_neg] at h2
  change Tendsto (fun k=>∫ x,‖Xk k x+Yk k x‖^p) atTop (𝓝 (∫ x,‖X x+Y x‖^p)) at h1
  change Tendsto (fun k=>∫ x,‖Xk k x-Yk k x‖^p) atTop (𝓝 (∫ x,‖X x-Y x‖^p)) at h2
  have hp' : 0≤1/p := by positivity
  have hL := ((Real.continuousAt_rpow_const _ (1/p) (Or.inr hp')).tendsto).comp h1
  have hR := ((Real.continuousAt_rpow_const _ (1/p) (Or.inr hp')).tendsto).comp h2
  apply le_of_tendsto_of_tendsto hL (hR.const_mul (p-1))
  filter_upwards [] with k
  have hFk := actual_cutoff_primitive_support F (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  have hGk := actual_cutoff_primitive_support G (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  exact literal_euclidean_compact_CAR_primitive_norm B hCAR hExterior (Fk k) (Gk k) (2*actualCutoffRadius k) p
    (by linarith only [actualCutoffRadius_ge_one k]) hp hFk.1 hGk.1 hFk.2 hGk.2

#print axioms IwaniecMartin.literal_euclidean_decaying_CAR_primitive_norm
end IwaniecMartin
