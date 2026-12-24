import LiebActualFullEuclideanMarginalPartial

/-! Ordinary physical test functions on retained R^d, not an
abstract test class. All coordinate weak derivatives of the actual
root marginal satisfy the smooth compact test graph, with the total
kinetic inequality summed over the actual retained coordinates. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)
local notation "Z" => (Fin n→ℝ)

theorem actual_retained_coordinate_line_derivative (j : Fin (n+1)) (z : Z) (t : ℝ) :
    HasDerivAt (fun s=>j.insertNth s z) (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1) t := by
  let e : E := Pi.single j 1
  have hEq (s : ℝ) : j.insertNth s z=j.insertNth t z+(s-t) • e := by
    funext i
    by_cases he : i=j
    · subst i
      simp [e,Pi.single_eq_same,Fin.insertNth_apply_same]
    · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he
      rw [←hk,Fin.insertNth_apply_succAbove,Pi.add_apply,Pi.smul_apply,Fin.insertNth_apply_succAbove]
      simp [e,Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
  have h := ((((hasDerivAt_id t).sub_const t).smul_const e)).const_add (j.insertNth t z)
  simpa only [←hEq,one_smul] using h

theorem actual_retained_smooth_test_line_derivative (j : Fin (n+1)) (φ : ActualScalarSmoothTest E) (z : Z) (t : ℝ) :
    HasDerivAt (fun s=>φ.value (j.insertNth s z))
      (fderiv ℝ φ.value (j.insertNth t z) (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)) t := by
  have h := (φ.smooth.differentiable (by simp) (j.insertNth t z)).hasFDerivAt.comp_hasDerivAt t
    (actual_retained_coordinate_line_derivative j z t)
  exact h

theorem actual_full_root_marginal_sobolev_weak_graph
    (F : ℕ→E×Y→V) (D : Fin (n+1)→ℕ→E×Y→V) (f : E×Y→V) (d : Fin (n+1)→E×Y→V)
    (hF : ∀ n,Continuous (F n)) (hD : ∀ j n,Continuous (D j n))
    (hKF : ∀ n,HasCompactSupport (F n)) (hKD : ∀ j n,HasCompactSupport (D j n))
    (hDer : ∀ j n z t y,HasDerivAt (fun s=>F n (j.insertNth s z,y)) (D j n (j.insertNth t z,y)) t)
    (hf : MemLp f 2 ((volume : Measure E).prod ν)) (hd : ∀ j,MemLp (d j) 2 ((volume : Measure E).prod ν))
    (hS : Tendsto (fun n=>∫ p,‖F n p-f p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ p,‖D j n p-d j p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    let a := actualFullRootDensity ν f
    let b (j : Fin (n+1)) := actualFullRootDensityJet ν f (d j)
    MemLp a 2 ∧ (∀ j,MemLp (b j) 2) ∧ (∫ x,(a x)^2)=∫ p,‖f p‖^2 ∂(volume : Measure E).prod ν ∧
      (∑ j,∫ x,(b j x)^2)≤∑ j,∫ p,‖d j p‖^2 ∂(volume : Measure E).prod ν ∧
      ActualScalarWeakPair volume (fun φ : ActualScalarSmoothTest E=>φ.value)
        (fun j φ x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)) a b := by
  have h (j : Fin (n+1)) := actual_full_marginal_coordinate_weak_partial ν j F (D j) f (d j)
    hF (hD j) hKF (hKD j) (hDer j) hf (hd j) hS (hSd j)
  refine ⟨(h 0).1,fun j=>(h j).2.1,(h 0).2.2.1,Finset.sum_le_sum (fun j _=>(h j).2.2.2.1),?_⟩
  intro j φ
  let e : E := Pi.single j 1
  exact (h j).2.2.2.2 φ.value (fun x=>fderiv ℝ φ.value x e) φ.smooth.continuous
    ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
    φ.compact (φ.compact.fderiv_apply ℝ e) (actual_retained_smooth_test_line_derivative j φ)

#print axioms actual_retained_coordinate_line_derivative
#print axioms actual_retained_smooth_test_line_derivative
#print axioms actual_full_root_marginal_sobolev_weak_graph
end LiebFiniteSpinSewing

