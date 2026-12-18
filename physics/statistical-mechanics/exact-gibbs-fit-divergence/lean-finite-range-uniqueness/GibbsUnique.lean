import GibbsPressurePF
import GibbsMidpoint
import GibbsStrict
import GibbsStationary
open scoped BigOperators
open MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ
theorem minimizers_differ_by_vertex_coboundary (r : A) (hr : Flow S T r)
    (W : Submodule ℝ A) (f g : W)
    (hf : ∀ z : W, exactBinaryObjective r hr f.val ≤ exactBinaryObjective r hr z.val)
    (hg : ∀ z : W, exactBinaryObjective r hr g.val ≤ exactBinaryObjective r hr z.val) :
    ∃ c : ℝ, ∃ h : (Fin k → Bool) → ℝ, ∀ e, f.val e-g.val e = c+h (T e)-h (S e) := by
  classical
  let F := f.val
  let G := g.val
  let H : W := (1/2 : ℝ) • (f+g)
  have hH : H.val = midpoint F G := by funext e; change (1/2:ℝ)*(F e+G e) = (F e+G e)/2; ring
  obtain ⟨l,hl,u,hu,he⟩ := exact_binary_transfer_eigenpair F
  obtain ⟨m,hm,v,hv,hg₀⟩ := exact_binary_transfer_eigenpair G
  obtain ⟨a,ha,w,hw,ha₀⟩ := exact_binary_transfer_eigenpair (midpoint F G)
  let P := pressure S T (source_surjective k) r hr
  have hp₁ : P F = Real.log l :=
    actual_path_pressure_is_log_transfer_eigenvalue S T F (source_surjective k) r hr l hl u hu he
  have hp₂ : P G = Real.log m :=
    actual_path_pressure_is_log_transfer_eigenvalue S T G (source_surjective k) r hr m hm v hv hg₀
  have hp₃ : P (midpoint F G) = Real.log a :=
    actual_path_pressure_is_log_transfer_eigenvalue S T (midpoint F G)
      (source_surjective k) r hr a ha w hw ha₀
  let C := Real.sqrt l * Real.sqrt m
  let x := fun i => Real.sqrt (u i)*Real.sqrt (v i)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr hm)
  have hx (i : Fin k → Bool) : 0 < x i :=
    mul_pos (Real.sqrt_pos.mpr (hu i)) (Real.sqrt_pos.mpr (hv i))
  have hsuper (i : Fin k → Bool) :
      matApply (transfer S T (midpoint F G)) x i ≤ C*x i :=
    (midpoint_pointwise_le S T F G u v l m hu hv hl hm he hg₀ i).1
  have hlogC : Real.log C = (Real.log l + Real.log m)/2 := by
    dsimp [C]
    rw [Real.log_mul (Real.sqrt_pos.mpr hl).ne' (Real.sqrt_pos.mpr hm).ne',
      Real.log_sqrt hl.le,Real.log_sqrt hm.le]
    ring
  have hobj : (P F + P G)/2 ≤ P (midpoint F G) := by
    have h := hf H
    have hh := hg f
    have hHmean : mean r H.val = (mean r F+mean r G)/2 := by
      change mean r ((1/2:ℝ) • (F+G)) = _
      rw [mean_smul,mean_add]
      ring
    unfold exactBinaryObjective at h hh
    change P F - Real.log 2 + mean r F ≤ P H.val - Real.log 2 + mean r H.val at h
    change P G - Real.log 2 + mean r G ≤ P F - Real.log 2 + mean r F at hh
    rw [hHmean,hH] at h
    linarith
  have hEq (e : Block k) : edgeWeight S T F u l e = edgeWeight S T G v m e := by
    by_contra hne
    have hstrict : matApply (transfer S T (midpoint F G)) x (S e) < C*x (S e) :=
      (midpoint_pointwise_le S T F G u v l m hu hv hl hm he hg₀ (S e)).2 e rfl hne
    have hh : a < C := primitive_eigen_lt_of_strict_super _ (transfer_nonneg S T _)
      k (fun i j => trail_transfer_positive S T _ (binary_connected_in_k i j))
      w x hw hx a C ha hC ha₀ hsuper ⟨S e,hstrict⟩
    have hlog := Real.log_lt_log ha hh
    rw [hp₁,hp₂,hp₃] at hobj
    rw [hlogC] at hlog
    exact (not_lt_of_ge hobj) hlog
  refine ⟨Real.log m - Real.log l, fun i => Real.log (u i)-Real.log (v i), fun e => ?_⟩
  have h := congrArg Real.log (hEq e)
  unfold edgeWeight at h
  rw [Real.log_div (mul_pos (Real.exp_pos _) (hu _)).ne' (mul_pos hl (hu _)).ne',
      Real.log_div (mul_pos (Real.exp_pos _) (hv _)).ne' (mul_pos hm (hv _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (hu _).ne',
      Real.log_mul (Real.exp_pos _).ne' (hv _).ne',
      Real.log_mul hl.ne' (hu _).ne',Real.log_mul hm.ne' (hv _).ne',
      Real.log_exp,Real.log_exp] at h
  change F e-G e = _
  linarith

theorem coboundary_mean_difference (f g : A) (c : ℝ) (h : (Fin k → Bool) → ℝ)
    (hh : ∀ e, f e-g e = c+h (T e)-h (S e)) (p : A) (hp : Flow S T p) :
    mean p f-mean p g = c := by
  have hst : (∑ e, p e*h (T e)) = ∑ e, p e*h (S e) := by
    rw [← outflow_weighted_sum T p h,← outflow_weighted_sum S p h]; simp only [hp.2.2]
  unfold mean
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,hh,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hp.2.1,one_mul,hst]
  ring

theorem exact_stationary_gibbs_fit_unique_modulo_physical_equivalence
    (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shift ν ν) (hpos : ∀ e : Block k, 0 < cylinderMass ν e)
    (W : Submodule ℝ A) :
    ∃ f : W, (∀ g : W, exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) f.val ≤
      exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) g.val) ∧
      ∀ g : W, (∀ z : W, exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) g.val ≤
        exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) z.val) →
      ∃ c : ℝ, ∃ h : (Fin k → Bool) → ℝ,
        (∀ e, f.val e-g.val e = c+h (T e)-h (S e)) ∧
        ∀ (ξ : Measure Configuration) [IsProbabilityMeasure ξ],
          MeasurePreserving shift ξ ξ →
          (∫ x, f.val (cut (k+1) x) ∂ξ) - (∫ x, g.val (cut (k+1) x) ∂ξ) = c := by
  obtain ⟨f,hf,-⟩ := exact_fit_of_stationary_binary_expectation ν hν hpos W
  refine ⟨f,hf,fun g hg => ?_⟩
  obtain ⟨c,h,hh⟩ := minimizers_differ_by_vertex_coboundary _ (cylinderMass_is_flow ν hν) W f g hf hg
  refine ⟨c,h,hh,?_⟩
  intro ξ _ hξ
  rw [← mean_eq_stationary_expectation, ← mean_eq_stationary_expectation]
  exact coboundary_mean_difference f.val g.val c h hh _ (cylinderMass_is_flow ξ hξ)
#print axioms exact_stationary_gibbs_fit_unique_modulo_physical_equivalence
end GibbsFit.Binary
