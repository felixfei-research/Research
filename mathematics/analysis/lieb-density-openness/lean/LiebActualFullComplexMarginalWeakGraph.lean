import LiebActualFullMarginalWeakGraph

/-! Full retained complex Hilbert-valued physical marginal: every
actual Euclidean partial derivative, genuine smooth test graph,
correct mass and total directional kinetic inequality. The real
inner product is explicitly the real part of the complex one. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)

theorem actual_full_complex_marginal_jet_formula (f d : E×Y→V) (x : E) :
    actualFullRootDensityJet ν f d x=
      (Real.sqrt (∫ y,‖f (x,y)‖^2 ∂ν))⁻¹*(∫ y,(inner ℂ (f (x,y)) (d (x,y))).re ∂ν) := by
  unfold actualFullRootDensityJet actualFullRootDensity
  simp_rw [real_inner_eq_re_inner ℂ]
  rfl

theorem actual_full_complex_root_marginal_sobolev_weak_graph
    (F : ℕ→E×Y→V) (D : Fin (n+1)→ℕ→E×Y→V) (f : E×Y→V) (d : Fin (n+1)→E×Y→V)
    (hF : ∀ n,Continuous (F n)) (hD : ∀ j n,Continuous (D j n))
    (hKF : ∀ n,HasCompactSupport (F n)) (hKD : ∀ j n,HasCompactSupport (D j n))
    (hDer : ∀ j n z t y,HasDerivAt (fun s=>F n (j.insertNth s z,y)) (D j n (j.insertNth t z,y)) t)
    (hf : MemLp f 2 ((volume : Measure E).prod ν)) (hd : ∀ j,MemLp (d j) 2 ((volume : Measure E).prod ν))
    (hS : Tendsto (fun n=>∫ p,‖F n p-f p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ p,‖D j n p-d j p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    let a (x : E) := Real.sqrt (∫ y,‖f (x,y)‖^2 ∂ν)
    let b (j : Fin (n+1)) (x : E) := (a x)⁻¹*(∫ y,(inner ℂ (f (x,y)) (d j (x,y))).re ∂ν)
    MemLp a 2 ∧ (∀ j,MemLp (b j) 2) ∧ (∫ x,(a x)^2)=∫ p,‖f p‖^2 ∂(volume : Measure E).prod ν ∧
      (∑ j,∫ x,(b j x)^2)≤∑ j,∫ p,‖d j p‖^2 ∂(volume : Measure E).prod ν ∧
      ActualScalarWeakPair volume (fun φ : ActualScalarSmoothTest E=>φ.value)
        (fun j φ x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)) a b := by
  simpa only [actualFullRootDensity,actual_full_complex_marginal_jet_formula] using
    actual_full_root_marginal_sobolev_weak_graph ν F D f d hF hD hKF hKD hDer hf hd hS hSd

#print axioms actual_full_complex_marginal_jet_formula
#print axioms actual_full_complex_root_marginal_sobolev_weak_graph
end LiebFiniteSpinSewing

