import FHCharges
import FHMatchingScale

open Set Filter
open scoped BigOperators Topology
namespace FHActual
noncomputable section

def geoScale (N : ℕ) (b : ℝ) := b/Real.sqrt (N:ℝ)
def actualChord {n : ℕ} (ξ : Fin n→ℂ) (N : ℕ) (b : ℝ) (ij : Fin n×Fin n) :=
  euclidean3 (sphere (geoScale N b • ξ ij.1)) (sphere (geoScale N b • ξ ij.2))
def totalCharge {n : ℕ} (γ : Fin n→ℝ) := ∑ i,γ i
def chargeSquareSum {n : ℕ} (γ : Fin n→ℝ) := ∑ i,(γ i)^2/8

def vertexLog {n : ℕ} (ξ : Fin n→ℂ) (u : ℝ) (i : Fin n) :=
  (1/2:ℝ)*Real.log (1+u^2*‖ξ i‖^2)

def siteLogConst {n : ℕ} (ξ : Fin n→ℂ) (ij : Fin n×Fin n) :=
  -(1/2:ℝ)-Real.log ‖ξ ij.1-ξ ij.2‖

def pairLogConst {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) :=
  ∑ ij ∈ pairSet n, pairPower γ ij * siteLogConst ξ ij

def geoLogError {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (u : ℝ) :=
  ∑ ij ∈ pairSet n,pairPower γ ij * (vertexLog ξ u ij.1+vertexLog ξ u ij.2)

def separatedKernelLog {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (N : ℕ) (b : ℝ) :=
  ∑ ij ∈ pairSet n, pairPower γ ij * Real.log (2*Real.exp (-(1/2:ℝ))/actualChord ξ N b ij)

theorem physical_pair_log {n : ℕ} (ξ : Fin n→ℂ) {N : ℕ} (hN : 0<N) {b : ℝ} (hb : 0<b)
    (ij : Fin n×Fin n) (hdist : ξ ij.1 ≠ ξ ij.2) :
    Real.log (2*Real.exp (-(1/2:ℝ))/actualChord ξ N b ij) =
      (1/2:ℝ)*Real.log (N:ℝ)-Real.log b+siteLogConst ξ ij+
        vertexLog ξ (geoScale N b) ij.1+vertexLog ξ (geoScale N b) ij.2 := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hs := Real.sqrt_pos.2 hN'
  have ht : 0<geoScale N b := div_pos hb hs
  have hx : 0<‖ξ ij.1-ξ ij.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdist)
  have hz (i : Fin n) : 0<1+geoScale N b^2*‖ξ i‖^2 := by positivity
  unfold actualChord
  rw [actual_scaled_chord ht.le]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hx.ne',
    Real.log_mul (by norm_num) ht.ne',
    Real.log_mul ((Real.sqrt_pos.2 (hz _)).ne') ((Real.sqrt_pos.2 (hz _)).ne'),
    Real.log_sqrt (hz _).le,Real.log_sqrt (hz _).le]
  unfold vertexLog siteLogConst geoScale
  rw [Real.log_div hb.ne' hs.ne',Real.log_sqrt hN'.le]
  ring

theorem physical_pair_sum {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (hξ : Function.Injective ξ)
    {N : ℕ} (hN : 0<N) {b : ℝ} (hb : 0<b) :
    separatedKernelLog γ ξ N b =
      pairTotal γ*((1/2:ℝ)*Real.log (N:ℝ)-Real.log b) +
        pairLogConst γ ξ+geoLogError γ ξ (geoScale N b) := by
  unfold separatedKernelLog pairTotal pairLogConst geoLogError
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh : ξ ij.1 ≠ ξ ij.2 := fun he=>((Finset.mem_filter.mp hij).2.ne) (hξ he)
  rw [physical_pair_log ξ hN hb ij hh]
  ring

lemma geoLog_cont {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) :
    ContinuousAt (geoLogError γ ξ) 0 := by
  unfold geoLogError vertexLog
  apply Continuous.continuousAt
  refine continuous_finset_sum _ (fun ij _ => continuous_const.mul ?_)
  have hh (i : Fin n) : Continuous (fun u : ℝ => (1/2:ℝ)*Real.log (1+u^2*‖ξ i‖^2)) := by
    apply continuous_const.mul
    exact (continuous_const.add ((continuous_id.pow 2).mul continuous_const)).log (fun x => by positivity)
  exact (hh _).add (hh _)

lemma geoLog_at_zero {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) : geoLogError γ ξ 0=0 := by
  simp [geoLogError,vertexLog]

end
end FHActual
