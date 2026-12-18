import AABEulerCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
open Set Finset
open scoped ContDiff
noncomputable section
namespace OnlineTreeControl

abbrev State (K : ℕ) := Fin K → ℝ
abbrev Rates (K : ℕ) := (Fin K × Fin K ⊕ Fin K) → ℝ

def qOf {K : ℕ} (u : Rates K) (i j : Fin K) : ℝ := u (.inl (i,j))
def gOf {K : ℕ} (u : Rates K) (i : Fin K) : ℝ := u (.inr i)

def dynamics {K : ℕ} (z : State K) (u : Rates K) : State K := drift z (qOf u) (gOf u)

def running {K : ℕ} (z : State K) (u : Rates K) : ℝ :=
    (∑ i, ∑ j, pairRate z i j * (qOf u i j)^2/2) +
      ∑ i, giantRate z i * (gOf u i)^2/2

def terminal {K : ℕ} (A : ℝ) (z : State K) : ℝ := A * ∑ i,z i

def initial (K : ℕ) : State K := fun k => if k.val = 0 then 1 else 0

theorem initial_feasible (K : ℕ) : feasible (initial K) := by
  by_cases h : 0 < K
  · have he : initial K = atom (⟨0,h⟩ : Fin K) := by
      funext k
      unfold initial atom
      have hiff : k.val = 0 ↔ k = (⟨0,h⟩ : Fin K) :=
        ⟨fun hh => Fin.ext hh, fun hh => congrArg Fin.val hh⟩
      simp [hiff]
    rw [he]
    refine ⟨fun i => ?_, ?_⟩
    · simp [atom]; split <;> norm_num
    · rw [atom_mass]; norm_num
  · have hk : K = 0 := by omega
    subst K
    exact ⟨fun i => Fin.elim0 i, by simp [smallMass]⟩

theorem continuous_mass (K : ℕ) : Continuous (smallMass K) := by
  unfold smallMass
  fun_prop

theorem feasible_closed (K : ℕ) : IsClosed {z : State K | feasible z} := by
  have h : {z : State K | feasible z} =
    (⋂ k : Fin K, (fun z : State K => z k) ⁻¹' Ici 0) ∩ (smallMass K ⁻¹' Iic 1) := by
    ext x
    simp [feasible]
  rw [h]
  exact (isClosed_iInter fun _ => isClosed_Ici.preimage (continuous_apply _)).inter
    (isClosed_Iic.preimage (continuous_mass K))

theorem feasible_compact (K : ℕ) : IsCompact {z : State K | feasible z} := by
  have h := (isCompact_Icc : IsCompact (Icc (0 : State K) 1))
  apply h.of_isClosed_subset (feasible_closed K)
  exact fun z hz => ⟨hz.1, z_le_one hz⟩

theorem feasible_convex (K : ℕ) : Convex ℝ {z : State K | feasible z} := by
  intro z hz w hw a b ha hb hab
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hz.1 k)) (mul_nonneg hb (hw.1 k)), ?_⟩
  have he : smallMass K (a • z+b • w) = a*smallMass K z+b*smallMass K w := by
    simp only [smallMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib, mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [he]
  have hz' := mul_le_mul_of_nonneg_left hz.2 ha
  have hw' := mul_le_mul_of_nonneg_left hw.2 hb
  linarith

theorem pairRate_smooth {K : ℕ} (i j : Fin K) :
    ContDiff ℝ ∞ (fun z : State K => pairRate z i j) := by
  unfold pairRate
  by_cases h : i=j
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]
    by_cases h' : i<j
    · simp only [h', if_true]; fun_prop
    · simp only [h', if_false]; fun_prop

theorem giantRate_smooth {K : ℕ} (i : Fin K) :
    ContDiff ℝ ∞ (fun z : State K => giantRate z i) := by
  unfold giantRate giantMass smallMass
  fun_prop

theorem joint_running_smooth (K : ℕ) :
    ContDiff ℝ ∞ (fun p : State K × Rates K => running p.1 p.2) := by
  unfold running qOf gOf
  exact ContDiff.add
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (((pairRate_smooth i j).comp contDiff_fst).mul
        (((contDiff_apply ℝ ℝ (Sum.inl (i,j))).comp contDiff_snd).pow 2)).div_const _)
    (ContDiff.sum fun i _ =>
      (((giantRate_smooth i).comp contDiff_fst).mul
        (((contDiff_apply ℝ ℝ (Sum.inr i)).comp contDiff_snd).pow 2)).div_const _)

theorem joint_dynamics_smooth (K : ℕ) :
    ContDiff ℝ ∞ (fun p : State K × Rates K => dynamics p.1 p.2) := by
  apply contDiff_pi.2
  intro k
  unfold dynamics drift qOf gOf
  exact ContDiff.add
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (((pairRate_smooth i j).comp contDiff_fst).mul
        ((contDiff_apply ℝ ℝ (Sum.inl (i,j))).comp contDiff_snd )).mul contDiff_const)
    (ContDiff.sum fun i _ =>
      (((giantRate_smooth i).comp contDiff_fst).mul
        ((contDiff_apply ℝ ℝ (Sum.inr i)).comp contDiff_snd )).mul contDiff_const)

#print axioms feasible_compact
#print axioms joint_dynamics_smooth
#print axioms joint_running_smooth
end OnlineTreeControl
