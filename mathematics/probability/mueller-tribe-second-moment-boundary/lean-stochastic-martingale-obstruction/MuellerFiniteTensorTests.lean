import MuellerCompactTimeIntegral

open MeasureTheory InnerProductSpace
open scoped Topology
namespace MuellerMartingale
noncomputable section
open MuellerPair

def physicallyNormalizedTensor {d : ℕ} (f g : Euc d → ℝ) (z : PairE (d:=d)) : ℝ :=
  tensorTest f g ((physicalToNormal d).symm z)

theorem normalized_tensor_pullback {d : ℕ} (f g : Euc d → ℝ)
    (z : WithLp 2 (Euc d × Euc d)) :
    physicallyNormalizedTensor f g (physicalPairIsometry d z) = tensorTest f g z.ofLp := by
  simp [physicallyNormalizedTensor,physicalPairIsometry_readout]

theorem normalized_tensor_smooth {d : ℕ} (f g : Euc d → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (physicallyNormalizedTensor f g) := by
  let p := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc d)
  let e := (physicalPairIsometry d).symm.toContinuousLinearEquiv
  have hF : ContDiff ℝ 2 (fun w : WithLp 2 (Euc d × Euc d) => tensorTest f g w.ofLp) :=
    (hf.comp (contDiff_fst.comp p.contDiff)).mul (hg.comp (contDiff_snd.comp p.contDiff))
  have h := hF.comp e.contDiff
  exact h

theorem normalized_tensor_kinetic {d : ℕ} (f g : Euc d → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Euc d × Euc d) :
    laplacian (physicallyNormalizedTensor f g) (physicalToNormal d z) =
      tensorTest (laplacian f) g z + tensorTest f (laplacian g) z := by
  let w := WithLp.toLp 2 z
  have h := actual_pair_laplacian_normalized (physicallyNormalizedTensor f g)
    (normalized_tensor_smooth f g hf hg) w
  have he : (fun w : WithLp 2 (Euc d × Euc d) =>
    physicallyNormalizedTensor f g (physicalToNormal d w.ofLp)) =
      fun w => tensorTest f g w.ofLp := by
    funext x
    simp [physicallyNormalizedTensor]
  rw [he] at h
  exact h.symm.trans (physical_tensor_laplacian f g hf hg w)

theorem laplacian_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → PairE (d:=d) → ℝ)
    (hF : ∀ i ∈ s,ContDiff ℝ 2 (F i)) :
    laplacian (∑ i ∈ s,F i) = ∑ i ∈ s,laplacian (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    funext x
    change (∑ i, iteratedFDeriv ℝ 2 (fun _ : PairE (d:=d) => (0:ℝ)) x _) = 0
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hiC := hF i (Finset.mem_insert_self _ _)
    have hsC : ∀ j ∈ s,ContDiff ℝ 2 (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hS : ContDiff ℝ 2 (∑ j ∈ s,F j) := by
      rw [show (∑ j ∈ s,F j) = (fun x => ∑ j ∈ s,F j x) by funext x; simp [Finset.sum_apply]]
      exact ContDiff.sum hsC
    funext x
    exact (hiC.contDiffAt.laplacian_add hS.contDiffAt).trans
      (congrArg (fun y => laplacian (F i) x+y x) (ih hsC))

def finiteMeasureEquation {d : ℕ} (ρ₀ ρt ρkin ρpot : Measure (PairE (d:=d)))
    (f : PairE (d:=d) → ℝ) : Prop :=
  (∫ y,f y ∂ρt) = (∫ y,f y ∂ρ₀) + (1/2)*(∫ y,laplacian f y ∂ρkin) + (∫ y,f y ∂ρpot)

theorem finite_measure_equation_finset {d : ℕ} {ι : Type*}
    (ρ₀ ρt ρkin ρpot : Measure (PairE (d:=d))) (s : Finset ι)
    (F : ι → PairE (d:=d) → ℝ) (hF : ∀ i ∈ s,ContDiff ℝ 2 (F i))
    (h₀ : ∀ i ∈ s,Integrable (F i) ρ₀) (ht : ∀ i ∈ s,Integrable (F i) ρt)
    (hk : ∀ i ∈ s,Integrable (laplacian (F i)) ρkin)
    (hp : ∀ i ∈ s,Integrable (F i) ρpot)
    (hEq : ∀ i ∈ s, finiteMeasureEquation ρ₀ ρt ρkin ρpot (F i)) :
    finiteMeasureEquation ρ₀ ρt ρkin ρpot (∑ i ∈ s,F i) := by
  unfold finiteMeasureEquation
  rw [laplacian_finset_sum s F hF]
  simp_rw [Finset.sum_apply]
  rw [integral_finset_sum s ht,integral_finset_sum s h₀,integral_finset_sum s hk,
    integral_finset_sum s hp]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hEq

/-- Only the classical approximation of the C² test by fixed-support tensor
sums is a density input; the closure itself is proved for literal Laplacians. -/
theorem finite_measure_equation_under_tensor_density {d : ℕ}
    (ρ₀ ρt ρkin ρpot : Measure (PairE (d:=d)))
    [IsFiniteMeasure ρ₀] [IsFiniteMeasure ρt] [IsFiniteMeasure ρkin] [IsFiniteMeasure ρpot]
    (φ : PairE (d:=d) → ℝ)
    (N : ℕ → ℕ) (f g : (n : ℕ) → Fin (N n) → Euc d → ℝ)
    (hF : ∀ n i, ContDiff ℝ 2 (f n i)) (hG : ∀ n i, ContDiff ℝ 2 (g n i))
    (i₀ : ∀ n i, Integrable (physicallyNormalizedTensor (f n i) (g n i)) ρ₀)
    (it : ∀ n i, Integrable (physicallyNormalizedTensor (f n i) (g n i)) ρt)
    (ik : ∀ n i, Integrable (laplacian (physicallyNormalizedTensor (f n i) (g n i))) ρkin)
    (ip : ∀ n i, Integrable (physicallyNormalizedTensor (f n i) (g n i)) ρpot)
    (hEq : ∀ n i, finiteMeasureEquation ρ₀ ρt ρkin ρpot (physicallyNormalizedTensor (f n i) (g n i)))
    (a : ℕ → PairE (d:=d) → ℝ := fun n => ∑ i,physicallyNormalizedTensor (f n i) (g n i))
    (ha : ∀ n, a n = ∑ i,physicallyNormalizedTensor (f n i) (g n i) := by intro; rfl)
    (hMak : ∀ n, Measurable (laplacian (a n)))
    (C D : ℝ) (hBa : ∀ n z, ‖a n z‖ ≤ C) (hBk : ∀ n z, ‖laplacian (a n) z‖ ≤ D)
    (hL : ∀ z, Filter.Tendsto (fun n => a n z) Filter.atTop (𝓝 (φ z)))
    (hLk : ∀ z, Filter.Tendsto (fun n => laplacian (a n) z) Filter.atTop (𝓝 (laplacian φ z))) :
    finiteMeasureEquation ρ₀ ρt ρkin ρpot φ := by
  have hMa n : Measurable (a n) := by
    rw [ha]
    have hc : ContDiff ℝ 2 (fun z => ∑ i,physicallyNormalizedTensor (f n i) (g n i) z) :=
      ContDiff.sum (fun i _ => normalized_tensor_smooth _ _ (hF n i) (hG n i))
    rw [show (∑ i,physicallyNormalizedTensor (f n i) (g n i)) = (fun z => ∑ i,physicallyNormalizedTensor (f n i) (g n i) z) by funext z; simp [Finset.sum_apply]]
    exact hc.continuous.measurable
  apply tensor_sequence_passes_to_C2_test ρ₀ ρt ρkin ρpot a (fun n => laplacian (a n))
    φ (laplacian φ) hMa hMak C D hBa hBk hL hLk
  intro n
  have hC : finiteMeasureEquation ρ₀ ρt ρkin ρpot (∑ i,physicallyNormalizedTensor (f n i) (g n i)) :=
    finite_measure_equation_finset ρ₀ ρt ρkin ρpot Finset.univ _
      (fun i _ => normalized_tensor_smooth _ _ (hF n i) (hG n i))
      (fun i _ => i₀ n i) (fun i _ => it n i) (fun i _ => ik n i) (fun i _ => ip n i)
      (fun i _ => hEq n i)
  rw [ha]
  exact hC

#print axioms finite_measure_equation_under_tensor_density
#print axioms normalized_tensor_kinetic
#print axioms laplacian_finset_sum
end
end MuellerMartingale
