import IwaniecActualCutoffPowerLimit

/-! The sharp Euclidean estimate passes to the noncompact physical
primitive pair with the paper's polynomial decay. Actual compact
cutoff inequalities and dominated convergence of both signed norm
integrals prove the same constant without a separate cutoff-limit
hypothesis. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "N" => ((n+1:ℕ):ℝ)

theorem literal_euclidean_decaying_primitive_norm
    (F G : ActualEuclideanC1Test d U)
    (C D E H : ℝ) (hC : 0≤C) (hD : 0≤D) (hE : 0≤E) (hH : 0≤H)
    (hF : ∀ x,‖F.value x‖≤C*(1+‖x‖)^(1-N))
    (hG : ∀ x,‖G.value x‖≤E*(1+‖x‖)^(1-N))
    (hX : ∀ x,‖actualEuclideanExteriorContinuous actualExteriorWedge F x‖≤D*(1+‖x‖)^(-N))
    (hY : ∀ x,‖actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G x‖≤H*(1+‖x‖)^(-N))
    (p : ℝ) (hp : 2<p) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  let Fk (k : ℕ) := actualCutoffPrimitive F (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  let Gk (k : ℕ) := actualCutoffPrimitive G (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  let Xk (k : ℕ) := actualEuclideanExteriorContinuous actualExteriorWedge (Fk k)
  let Yk (k : ℕ) := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (Gk k)
  have h1 := actual_cutoff_pair_power_limit F G C D E H hC hD hE hH hF hG hX hY 1 p (by norm_num) hp
  have h2 := actual_cutoff_pair_power_limit F G C D E H hC hD hE hH hF hG hX hY (-1) p (by norm_num) hp
  dsimp only at h1 h2
  simp only [one_smul] at h1
  simp only [neg_smul,one_smul,sub_eq_add_neg] at h2
  change Tendsto (fun k=>∫ x,‖Xk k x+Yk k x‖^p) atTop (𝓝 (∫ x,‖X x+Y x‖^p)) at h1
  change Tendsto (fun k=>∫ x,‖Xk k x-Yk k x‖^p) atTop (𝓝 (∫ x,‖X x-Y x‖^p)) at h2
  have hp' : 0≤1/p := by positivity
  have hL := ((Real.continuousAt_rpow_const _ (1/p) (Or.inr hp')).tendsto).comp h1
  have hR := ((Real.continuousAt_rpow_const _ (1/p) (Or.inr hp')).tendsto).comp h2
  apply le_of_tendsto_of_tendsto hL (hR.const_mul (p-1))
  filter_upwards [] with k
  have hFk := actual_cutoff_primitive_support F (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  have hGk := actual_cutoff_primitive_support G (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k])
  exact literal_euclidean_compact_exterior_primitive_norm (Fk k) (Gk k) (2*actualCutoffRadius k) p
    (by linarith only [actualCutoffRadius_ge_one k]) hp hFk.1 hGk.1 hFk.2 hGk.2

theorem actual_continuous_tail_decay_global
    {V : Type*} [NormedAddCommGroup V]
    (F : C(d→ℝ,V)) (R C a : ℝ) (hR : 1≤R) (hC : 0≤C) (ha : 0≤a)
    (hTail : ∀ x,R≤‖x‖→‖F x‖≤C*‖x‖^(-a)) :
    ∃ K≥0,∀ x,‖F x‖≤K*(1+‖x‖)^(-a) := by
  have hK : IsCompact (Metric.closedBall (0:d→ℝ) R) := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := (hK.image F.continuous).isBounded.exists_norm_le
  let K := max (C*2^a) (max M 0*(1+R)^a)
  have hK0 : 0≤K := le_trans (by positivity : 0≤C*2^a) (le_max_left _ _)
  refine ⟨K,hK0,?_⟩
  intro x
  have hBase : 0<1+‖x‖ := by positivity
  by_cases hx : R≤‖x‖
  · have hn : 0<‖x‖ := by linarith only [hR,hx]
    have h := Real.rpow_le_rpow_of_nonpos (show 0<(1+‖x‖)/2 by positivity)
      (show (1+‖x‖)/2≤‖x‖ by linarith only [hR,hx]) (by linarith : -a≤0)
    rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul] at h
    have h1 := (hTail x hx).trans (mul_le_mul_of_nonneg_left h hC)
    have he : C*((1+‖x‖)^(-a)*2^a)=C*2^a*(1+‖x‖)^(-a) := by ring
    rw [he] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hBase.le _))
  · have hx' : x∈Metric.closedBall (0:d→ℝ) R := by simpa [Metric.mem_closedBall,dist_zero_right] using (lt_of_not_ge hx).le
    have hB := hM _ (mem_image_of_mem _ hx')
    have hB' : ‖F x‖≤max M 0 := hB.trans (le_max_left _ _)
    have haR : (1+‖x‖)^a≤(1+R)^a :=
      Real.rpow_le_rpow hBase.le (by linarith only [lt_of_not_ge hx]) ha
    have hI : ‖F x‖*(1+‖x‖)^a≤max M 0*(1+R)^a :=
      mul_le_mul hB' haR (Real.rpow_nonneg hBase.le _) (le_max_right _ _)
    have hp : 0<(1+‖x‖)^a := Real.rpow_pos_of_pos hBase _
    have hT : ‖F x‖≤K/(1+‖x‖)^a := (le_div_iff₀ hp).mpr (hI.trans (le_max_right _ _))
    rw [div_eq_mul_inv,←Real.rpow_neg hBase.le] at hT
    exact hT

#print axioms IwaniecMartin.literal_euclidean_decaying_primitive_norm
#print axioms IwaniecMartin.actual_continuous_tail_decay_global
end IwaniecMartin
