import PoleChart
import MZResidueObserved
import MZBlockBiasEndpointDraft
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function MeasureTheory
open scoped BigOperators Topology
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

open scoped Matrix.Norms.Elementwise in
theorem elementwise_entry {A : ℂ → Mat} {z : ℂ} (hA : AnalyticAt ℂ A z) (i j : I) :
    AnalyticAt ℂ (fun w => A w i j) z := by
  exact ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hA

open scoped Matrix.Norms.L2Operator

def compressedMatrix (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (t : ℝ) : Mat :=
  Matrix.of (fun i j => MZResidue.compressedEntry U J i j t)

theorem norm_entry_bound (A : Mat) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  let b := EuclideanSpace.basisFun I ℂ
  let L := (Matrix.toEuclideanLin (𝕜:=ℂ) (m:=I) (n:=I)).trans LinearMap.toContinuousLinearMap A
  change ‖A i j‖ ≤ ‖L‖
  have h : L (b j) i = A i j := by
    simp [L,b,Matrix.toEuclideanLin_apply,Matrix.mulVec, dotProduct]
  rw [← h]
  have J : ‖L (b j) i‖ ≤ ‖L (b j)‖ := by
    exact PiLp.norm_apply_le (L (b j)) i
  exact J.trans (by simpa [b] using L.le_opNorm (b j))

theorem actual_entries_analytic (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (M γ : ℝ) (hM : 0≤M)
    (hd : ∀ t≥0, ‖compressedMatrix U J t‖≤M*Real.exp (-γ*t)) :
    ∀ z : ℂ, -γ<z.re → ∀ i j, AnalyticAt ℂ (fun w => MZResidue.actualG U J w i j) z := by
  intro z hz i j
  have h : ContinuousOn (MZResidue.compressedEntry U J i j) (Ioi 0) :=
    continuousOn_const.inner ((hc (J (MZResidue.e j))).mono Ioi_subset_Ici_self)
  exact MZResidue.laplace_analytic_halfplane (MZResidue.compressedEntry U J i j) M γ h hM
    (fun t ht => (norm_entry_bound (compressedMatrix U J t) i j).trans (hd t ht.le)) z hz

theorem actual_integral_matrix (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (C : ℝ→Mat) (hC : C=compressedMatrix U J)
    (hcont : ContinuousOn C (Ici 0)) (M γ : ℝ) (hM : 0≤M)
    (hd : ∀ t≥0, ‖C t‖≤M*Real.exp (-γ*t)) (z : ℂ) (hz : -γ<z.re) :
    (∫ t in Ioi (0:ℝ), MZBlockBias.laplaceInput C z t) = MZResidue.actualG U J z := by
  let f (t : ℝ) := MZBlockBias.laplaceInput C z t
  have Hm : ContinuousOn f (Ioi 0) :=
    (by unfold f MZBlockBias.laplaceInput; exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-z*(t:ℂ)))).continuousOn.smul (hcont.mono Ioi_subset_Ici_self))
  have hf : IntegrableOn f (Ioi 0) := by
    have hm := (integrableOn_exp_mul_Ioi (a:=-(z.re+γ)) (by linarith) (0:ℝ)).const_mul M
    apply hm.mono' (Hm.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold f MZBlockBias.laplaceInput
    rw [norm_smul,Complex.norm_exp,Complex.mul_re]
    have tpos : 0≤t := le_of_lt ht
    simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ ≤ Real.exp (-z.re*t)*(M*Real.exp (-γ*t)) :=
        mul_le_mul_of_nonneg_left (hd t tpos) (Real.exp_pos _).le
      _ = _ := by rw [show -(z.re+γ)*t = -z.re*t + -γ*t by ring,Real.exp_add]; ring
  ext i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  change L (∫ t in Ioi (0:ℝ), f t) = _
  rw [← L.integral_comp_comm hf]
  subst C
  rfl

#print axioms actual_entries_analytic
#print axioms actual_integral_matrix
end MZPoleCluster
