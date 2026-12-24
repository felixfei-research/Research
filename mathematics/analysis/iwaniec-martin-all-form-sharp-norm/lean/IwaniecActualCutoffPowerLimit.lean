import IwaniecActualCutoffProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! For primitives with the actual original polynomial decay estimates,
the compact cutoff fields converge in their p-th power norm integrals.
A common integrable Euclidean polynomial dominator is derived using
the literal product error and the finrank sharp tail integrability. -/
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "N" => ((n+1:ℕ):ℝ)

def actualCutoffRadius (k : ℕ) : ℝ := (k:ℝ)+1

theorem actualCutoffRadius_ge_one (k : ℕ) : 1≤actualCutoffRadius k := by
  unfold actualCutoffRadius
  have : (0:ℝ)≤(k:ℝ) := by positivity
  linarith

theorem actualCutoffRadius_eventually (b : ℝ) : ∀ᶠ k in atTop,b≤actualCutoffRadius k := by
  filter_upwards [eventually_ge_atTop ⌈b⌉₊] with k hk
  have he := (Nat.le_ceil b).trans (show (⌈b⌉₊:ℝ)≤(k:ℝ) by exact_mod_cast hk)
  unfold actualCutoffRadius
  linarith only [he]

theorem actual_cutoff_pair_power_limit
    (F G : ActualEuclideanC1Test d U)
    (C D E H : ℝ) (hC : 0≤C) (hD : 0≤D) (hE : 0≤E) (hH : 0≤H)
    (hF : ∀ x,‖F.value x‖≤C*(1+‖x‖)^(1-N))
    (hG : ∀ x,‖G.value x‖≤E*(1+‖x‖)^(1-N))
    (hX : ∀ x,‖actualEuclideanExteriorContinuous actualExteriorWedge F x‖≤D*(1+‖x‖)^(-N))
    (hY : ∀ x,‖actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G x‖≤H*(1+‖x‖)^(-N))
    (σ p : ℝ) (hσ : |σ|≤1) (hp : 2<p) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    let Xk (k : ℕ) := actualEuclideanExteriorContinuous actualExteriorWedge
      (actualCutoffPrimitive F (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k]))
    let Yk (k : ℕ) := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint)
      (actualCutoffPrimitive G (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k]))
    Tendsto (fun k=>∫ x,‖Xk k x+σ • Yk k x‖^p) atTop (𝓝 (∫ x,‖X x+σ • Y x‖^p)) := by
  obtain ⟨K,hK,hKD⟩ := actual_flat_cutoff_jet_uniform
  let B : d→U→L[ℝ]U := actualExteriorWedge
  let A : d→U→L[ℝ]U := fun j=>(B j).adjoint
  let X := actualEuclideanExteriorContinuous B F
  let Y := actualEuclideanExteriorContinuous A G
  let Xk (k : ℕ) := actualEuclideanExteriorContinuous B
    (actualCutoffPrimitive F (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k]))
  let Yk (k : ℕ) := actualEuclideanExteriorContinuous A
    (actualCutoffPrimitive G (actualCutoffRadius k) (by linarith only [actualCutoffRadius_ge_one k]))
  let P (k : ℕ) (x : d→ℝ) := ‖Xk k x+σ • Yk k x‖^p
  let Q (x : d→ℝ) := ‖X x+σ • Y x‖^p
  let Cx := D+3*K*C*(∑ j,‖B j‖)
  let Cy := H+3*K*E*(∑ j,‖A j‖)
  let M := Cx+Cy
  have hM : 0≤M := by dsimp [M,Cx,Cy]; positivity
  let dom (x : d→ℝ) := M^p*(1+‖x‖)^(-(N*p))
  have hInt : Integrable dom := by
    have hh : (Module.finrank ℝ (d→ℝ):ℝ)<N*p := by
      rw [Module.finrank_pi,Fintype.card_fin]
      have hN : 0<N := by positivity
      nlinarith only [hN,hp]
    exact (integrable_one_add_norm (μ:=volume) hh).const_mul _
  have hMeas (k : ℕ) : AEStronglyMeasurable (P k) volume :=
    (((Xk k).continuous.add (continuous_const.smul (Yk k).continuous)).norm.rpow_const
      (fun _=>Or.inr (by linarith : 0≤p))).aestronglyMeasurable
  have hDom (k : ℕ) (x : d→ℝ) : ‖P k x‖≤dom x := by
    have hx := actual_cutoff_exterior_polynomial_dominated B F (actualCutoffRadius k) C D K N
      (actualCutoffRadius_ge_one k) hC hD hK hKD hF hX x
    have hy := actual_cutoff_exterior_polynomial_dominated A G (actualCutoffRadius k) E H K N
      (actualCutoffRadius_ge_one k) hE hH hK hKD hG hY x
    have hσy : ‖σ • Yk k x‖≤‖Yk k x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right hσ (norm_nonneg (Yk k x))
    have hNrm : ‖Xk k x+σ • Yk k x‖≤M*(1+‖x‖)^(-N) :=
      (norm_add_le _ _).trans (((add_le_add hx (hσy.trans hy))).trans_eq (by dsimp [M,Cx,Cy]; ring))
    rw [show ‖P k x‖=P k x from Real.norm_eq_abs _ |>.trans (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))]
    apply (Real.rpow_le_rpow (norm_nonneg _) hNrm (by linarith : 0≤p)).trans_eq
    unfold dom
    rw [Real.mul_rpow hM (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity),show -N*p=-(N*p) by ring]
  have hLim (x : d→ℝ) : Tendsto (fun k=>P k x) atTop (𝓝 (Q x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [actualCutoffRadius_eventually ‖x‖] with k hk
    unfold P Q Xk Yk X Y
    rw [actual_cutoff_exterior_equal_inside B F _ _ x hk,actual_cutoff_exterior_equal_inside A G _ _ x hk]
  exact tendsto_integral_of_dominated_convergence dom hMeas hInt
    (fun k=>Eventually.of_forall (hDom k)) (Eventually.of_forall hLim)

#print axioms IwaniecMartin.actualCutoffRadius_eventually
#print axioms IwaniecMartin.actual_cutoff_pair_power_limit
end IwaniecMartin
