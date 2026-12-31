import KlingerTokenFairness
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PushyBethe

def stirlingTerm (m : ℕ) : ℝ := Real.sqrt (2*(m:ℝ)*Real.pi)*((m:ℝ)/Real.exp 1)^m

theorem choose_factorial_real {n k : ℕ} (hk : k≤n) :
    (n.choose k:ℝ)=(n.factorial:ℝ)/((k.factorial:ℝ)*(n-k).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have h' : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=n.factorial := by exact_mod_cast h
  apply (eq_div_iff (by positivity)).mpr
  nlinarith only [h']

theorem nat_mul_tendsto (D : ℕ) (hD : 0<D) : Tendsto (fun m : ℕ => D*m) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  exact eventually_atTop.mpr ⟨n,fun m hm=>hm.trans (by simpa using Nat.mul_le_mul_right m hD)⟩

theorem base_binomial_asymptotic_raw (D : ℕ) (hD : 2≤D) :
    (fun m : ℕ => ((D*m).choose m:ℝ)) ~[atTop]
      (fun m => stirlingTerm (D*m)/(stirlingTerm m*stirlingTerm ((D-1)*m))) := by
  have hN := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (nat_mul_tendsto D (by omega))
  have hM := Stirling.factorial_isEquivalent_stirling
  have hK := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (nat_mul_tendsto (D-1) (by omega))
  have h := hN.div (hM.mul hK)
  apply h.congr_left
  filter_upwards [] with m
  change (((D*m).factorial:ℝ)/((m.factorial:ℝ)*((D-1)*m).factorial))=((D*m).choose m:ℝ)
  have hm : m≤D*m := by simpa using Nat.mul_le_mul_right m (by omega : 1≤D)
  rw [choose_factorial_real hm]
  have he : D*m-m=(D-1)*m := by rw [Nat.sub_mul,one_mul]
  rw [he]

#print axioms choose_factorial_real
#print axioms base_binomial_asymptotic_raw
end PushyBethe
