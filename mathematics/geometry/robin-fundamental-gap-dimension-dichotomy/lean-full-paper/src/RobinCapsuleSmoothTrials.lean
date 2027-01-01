import RobinFixedSmoothTrial
import RobinPlanarRigidSpectrum
import RobinNonorthogonalTrial
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal BigOperators
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
def smoothCombination {N:ℕ} (f:Fin N→Point dim→ℝ) (a:Fin N→ℝ):Point dim→ℝ:=∑ i,a i•f i
theorem smooth_combination_smooth {N:ℕ} {f:Fin N→Point dim→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) (a:Fin N→ℝ):
    ContDiff ℝ 1 (smoothCombination f a):=by
  unfold smoothCombination
  rw [show (∑ i,a i•f i)=(fun x=>∑ i,a i*f i x) by funext x;simp]
  apply ContDiff.sum
  intro i hi
  exact contDiff_const.mul (hf i)
theorem H1_smooth_combination {N:ℕ} (K:Region dim) {f:Fin N→Point dim→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) (a:Fin N→ℝ):
    H1SmoothValue K (smoothCombination f a) (smooth_combination_smooth hf a)=∑ i,a i•H1SmoothValue K (f i) (hf i) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  have H (A:Finset (Fin N)) (hA:ContDiff ℝ 1 (∑ i∈A,a i•f i)):
      regionJet K (∑ i∈A,a i•f i) hA=∑ i∈A,a i•regionJet K (f i) (hf i) := by
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using regionJet_zero K
    | @insert j A hj ih =>
      have hS:ContDiff ℝ 1 (∑ i∈A,a i•f i):=by
        rw [show (∑ i∈A,a i•f i)=(fun x=>∑ i∈A,a i*f i x) by funext x;simp]
        apply ContDiff.sum
        intro i hi
        exact contDiff_const.mul (hf i)
      simp only [Finset.sum_insert hj]
      have hJ:ContDiff ℝ 1 (a j•f j):=by change ContDiff ℝ 1 (fun x=>a j*f j x);exact contDiff_const.mul (hf j)
      have E:=regionJet_add K (a j•f j) (∑ i∈A,a i•f i) hJ hS
      rw [E,regionJet_smul,ih hS]
  exact H Finset.univ (smooth_combination_smooth hf a)
theorem robin_smooth_rayleigh_upper (K:CenteredRegion dim) {β E:ℝ} (hβ:0≤β) (hE:0≤E) (k:ℕ)
    {f:Fin (k+1)→Point dim→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i))
    (hM:∀ a,a≠0→0<‖H1Mass K.region (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))‖^2)
    (hQ:∀ a,robinActualQ K β (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))≤
      E*‖H1Mass K.region (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))‖^2):
    robinEigenvalue K β k≤E := by
  apply robin_nonorthogonal_trial K hβ k hE (fun i=>H1SmoothValue K.region (f i) (hf i))
  · intro a ha hz
    have H:=hM a ha
    rw [H1_smooth_combination K.region hf a,hz,map_zero,norm_zero,zero_pow (by decide:2≠0)] at H
    exact (lt_irrefl _ H)
  · intro a
    simpa only [H1_smooth_combination K.region hf a] using hQ a
theorem robin_smooth_trial_exists (K:CenteredRegion dim) {β:ℝ} (hβ:0≤β) (k:ℕ) {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∃ f:Fin (k+1)→Point dim→ℝ,∃ hf:∀ i,ContDiff ℝ 1 (f i),
    (∀ a,(1-δ)*coefficientEnergy a≤‖H1Mass K.region (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))‖^2) ∧
    (∀ a,robinActualQ K β (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))≤(robinEigenvalue K β k+δ)*coefficientEnergy a) := by
  have hE:0≤robinEigenvalue K β k:=robin_eigenvalue_nonnegative K hβ k
  have hT:RobinPhysicalTrial K β (robinEigenvalue K β k) (k+1):=(robin_physical_trial_iff K hβ k hE).2 le_rfl
  obtain ⟨f,hf,hM,hQ⟩:=fixed_smooth_trial_approx K hδ hT
  refine ⟨f,hf,?_,?_⟩
  · intro a
    rw [H1_smooth_combination K.region hf a,robin_mass_matrix]
    exact hM a
  · intro a
    rw [H1_smooth_combination K.region hf a,robin_form_matrix]
    exact hQ a
#print axioms H1_smooth_combination
#print axioms robin_smooth_rayleigh_upper
#print axioms robin_smooth_trial_exists
end RobinFull
