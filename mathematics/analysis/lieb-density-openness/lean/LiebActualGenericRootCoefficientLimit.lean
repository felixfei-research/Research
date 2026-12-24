import LiebActualRootStrongDirichletClosure
import LiebActualGenericPairRootGraph

/-! Construct the original b of Lemma 4 as the actual scalar Dirichlet
root graph of the two nonnegative input roots, removing regularization
strongly in value and every Cartesian derivative. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_generic_root_coefficient_limit (Ω : Set X) (r s : ActualPhysicalRootApprox d)
    (B : ℕ→ActualPhysicalRootApprox d) (hB : ∀ n,ActualRootDirichletSupported Ω (B n))
    (b : X→ℝ) (hbm : Measurable b) (hbMem : MemLp b 2)
    (R S : ℕ→X→ℝ) (R0 S0 : X→ℝ)
    (hRM : ∀ n,Measurable (R n)) (hSM : ∀ n,Measurable (S n))
    (hR0M : Measurable R0) (hS0M : Measurable S0)
    (C : ℝ) (hC : 0≤C)
    (hRB : ∀ n x,|R n x|≤C) (hSB : ∀ n x,|S n x|≤C)
    (hR0B : ∀ x,|R0 x|≤C) (hS0B : ∀ x,|S0 x|≤C)
    (hRP : ∀ x,Tendsto (fun n=>R n x) atTop (𝓝 (R0 x)))
    (hSP : ∀ x,Tendsto (fun n=>S n x) atTop (𝓝 (S0 x)))
    (hBg : ∀ n j x,(B n).df j x=R n x*r.df j x+S n x*s.df j x)
    (hBstrong : Tendsto (fun n=>∫ x,((B n).f x-b x)^2) atTop (𝓝 0)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=b ∧ A.df=(fun j x=>R0 x*r.df j x+S0 x*s.df j x) := by
  let g j x := R0 x*r.df j x+S0 x*s.df j x
  have hgM j : Measurable (g j) := (hR0M.mul (r.dfMeasure j)).add (hS0M.mul (s.dfMeasure j))
  have hgMem j : MemLp (g j) 2 :=
    (actual_fixed_real_multiplier_memLp volume R0 (r.df j) hR0M.aestronglyMeasurable (r.dfMem j) C
      (by simpa only [Real.norm_eq_abs] using hR0B)).add
    (actual_fixed_real_multiplier_memLp volume S0 (s.df j) hS0M.aestronglyMeasurable (s.dfMem j) C
      (by simpa only [Real.norm_eq_abs] using hS0B))
  have hMul (P : ℕ→X→ℝ) (p D : X→ℝ)
      (hPM : ∀ n,Measurable (P n)) (hpM : Measurable p)
      (hD : MemLp D 2) (hp : ∀ x,|p x|≤C) (hP : ∀ n x,|P n x|≤C)
      (hPoint : ∀ x,Tendsto (fun n=>P n x) atTop (𝓝 (p x))) :
      Tendsto (fun n=>∫ x,(P n x*D x-p x*D x)^2) atTop (𝓝 0) := by
    have hi := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
    have h := actual_weighted_slice_strong_multiplication volume D (fun _=>D) p P C hC
      (by simpa only [Real.norm_eq_abs] using hp) (by simpa only [Real.norm_eq_abs] using hP)
      hD.aestronglyMeasurable (fun _=>hD.aestronglyMeasurable) hpM.aestronglyMeasurable
      (fun n=>(hPM n).aestronglyMeasurable) hi (fun _=>hi)
      (fun _=>by simp) (by simp) (Eventually.of_forall fun x=>Or.inr (hPoint x))
    simpa only [Real.norm_eq_abs,sq_abs,smul_eq_mul,mul_comm] using h
  have hgStrong j : Tendsto (fun n=>∫ x,((B n).df j x-g j x)^2) atTop (𝓝 0) := by
    let U n x := R n x*r.df j x
    let V n x := S n x*s.df j x
    let u x := R0 x*r.df j x
    let v x := S0 x*s.df j x
    have hU n := actual_fixed_real_multiplier_memLp volume (R n) (r.df j) (hRM n).aestronglyMeasurable (r.dfMem j) C (fun x=>by simpa only [Real.norm_eq_abs] using hRB n x)
    have hV n := actual_fixed_real_multiplier_memLp volume (S n) (s.df j) (hSM n).aestronglyMeasurable (s.dfMem j) C (fun x=>by simpa only [Real.norm_eq_abs] using hSB n x)
    have hu := actual_fixed_real_multiplier_memLp volume R0 (r.df j) hR0M.aestronglyMeasurable (r.dfMem j) C (by simpa only [Real.norm_eq_abs] using hR0B)
    have hv := actual_fixed_real_multiplier_memLp volume S0 (s.df j) hS0M.aestronglyMeasurable (s.dfMem j) C (by simpa only [Real.norm_eq_abs] using hS0B)
    have hUS := hMul R R0 (r.df j) hRM hR0M (r.dfMem j) hR0B (fun n x=>hRB n x) hRP
    have hVS := hMul S S0 (s.df j) hSM hS0M (s.dfMem j) hS0B (fun n x=>hSB n x) hSP
    have h := actual_L2_addition_from_strong volume U V u v (fun n=>(hU n).aestronglyMeasurable)
      (fun n=>(hV n).aestronglyMeasurable) hu.aestronglyMeasurable hv.aestronglyMeasurable
      (fun n=>(memLp_two_iff_integrable_sq_norm (hU n).aestronglyMeasurable).mp (hU n))
      (fun n=>(memLp_two_iff_integrable_sq_norm (hV n).aestronglyMeasurable).mp (hV n))
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
      (by simpa only [Real.norm_eq_abs,sq_abs,U,u] using hUS)
      (by simpa only [Real.norm_eq_abs,sq_abs,V,v] using hVS)
    simpa only [Real.norm_eq_abs,sq_abs,U,V,u,v,g,hBg] using h
  exact actual_root_Dirichlet_strong_closed Ω B hB b g hbm hgM hbMem hgMem hBstrong hgStrong
#print axioms actual_generic_root_coefficient_limit
end LiebFiniteSpinSewing
