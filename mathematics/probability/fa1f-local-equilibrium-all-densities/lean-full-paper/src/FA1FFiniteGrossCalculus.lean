import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace FA1FLine

def grossMoment {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ) (p : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∑ x,π x*(h t x)^(p t)

def grossLogMoment {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ) (p : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∑ x,π x*((h t x)^(p t)*Real.log (h t x))

def grossEnergyMoment {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ) (p : ℝ→ℝ)
    (t : ℝ) (dh : X→ℝ) : ℝ := ∑ x,π x*((h t x)^(p t-1)*dh x)

theorem grossMoment_hasDerivAt {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ) (p : ℝ→ℝ)
    {t pd : ℝ} (dh : X→ℝ) (hp : HasDerivAt p pd t)
    (hh : ∀ x,HasDerivAt (fun s=>h s x) (dh x) t) (hpos : ∀ x,0<h t x) :
    HasDerivAt (grossMoment π h p)
      (p t*grossEnergyMoment π h p t dh + pd*grossLogMoment π h p t) t := by
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun x _=>((hh x).rpow hp (hpos x)).const_mul (π x))
  convert H using 1
  unfold grossEnergyMoment grossLogMoment
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem grossLogNorm_hasDerivAt {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ) (p : ℝ→ℝ)
    {t pd : ℝ} (dh : X→ℝ) (hp : HasDerivAt p pd t)
    (hh : ∀ x,HasDerivAt (fun s=>h s x) (dh x) t) (hpos : ∀ x,0<h t x)
    (p0 : 0<p t) (A0 : 0<grossMoment π h p t) :
    HasDerivAt (fun s=>Real.log (grossMoment π h p s)/p s)
      ((pd*(p t*grossLogMoment π h p t-grossMoment π h p t*Real.log (grossMoment π h p t))+
        (p t)^2*grossEnergyMoment π h p t dh)/((p t)^2*grossMoment π h p t)) t := by
  have HA := grossMoment_hasDerivAt π h p dh hp hh hpos
  convert (HA.log A0.ne').div hp p0.ne' using 1
  field_simp [p0.ne',A0.ne']
  <;> ring

theorem grossMoment_entropy_identity {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ) (p : ℝ→ℝ)
    (t : ℝ) (hpos : ∀ x,0<h t x) :
    (∑ x,π x*((h t x)^(p t)*Real.log ((h t x)^(p t)))) -
      grossMoment π h p t*Real.log (grossMoment π h p t) =
      p t*grossLogMoment π h p t-grossMoment π h p t*Real.log (grossMoment π h p t) := by
  congr 1
  unfold grossLogMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Real.log_rpow (hpos x)]
  ring

#print axioms grossMoment_hasDerivAt
#print axioms grossLogNorm_hasDerivAt
#print axioms grossMoment_entropy_identity
end FA1FLine
