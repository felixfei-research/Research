import ASEPActualPalmTaggedCoefficientExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualVacancyLocalExpansion (ρ s:ℝ) (x y:ℂ) (b:Bool):ℂ:=
  x+y*(actualBulkCentered ρ s b:ℂ)

def actualVacancyLocalEmpty (ρ s:ℝ) (x y:ℂ):ℂ:=
  (1-(ρ:ℂ))*x-(s:ℂ)*y

def actualVacancyLocalOccupied (ρ s:ℝ) (x y:ℂ):ℂ:=
  (ρ:ℂ)*y-(s:ℂ)*x

theorem actualVacancyPhysicalLocal (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (x y:ℂ) (b:Bool):
    (1-(actualBulkOccupancy b:ℂ))*actualVacancyLocalExpansion ρ s x y b=
      actualVacancyLocalExpansion ρ s (actualVacancyLocalEmpty ρ s x y) (actualVacancyLocalOccupied ρ s x y) b:=by
  have hs0:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hχc:(s:ℂ)^2=(ρ:ℂ)*(1-(ρ:ℂ)):=by exact_mod_cast hχ
  cases b <;> simp [actualVacancyLocalExpansion,actualVacancyLocalEmpty,actualVacancyLocalOccupied,actualBulkCentered,actualBulkOccupancy] <;>
    push_cast <;> field_simp <;> linear_combination y*hχc

theorem actualVacancyLocalParseval (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (x y:ℂ):
    (∑ b:Bool,actualBulkBernoulliWeight ρ b*‖actualVacancyLocalExpansion ρ s x y b‖^2)=‖x‖^2+‖y‖^2:=by
  have hs0:s≠0:=hs.ne'
  simp [actualBulkBernoulliWeight,actualVacancyLocalExpansion,actualBulkCentered,actualBulkOccupancy,
    Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  nlinarith [congrArg (fun z:ℝ=>z*y.re^2) hχ,congrArg (fun z:ℝ=>z*y.im^2) hχ]

theorem actualVacancyPhysicalLocalSquare (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (x y:ℂ):
    (∑ b:Bool,actualBulkBernoulliWeight ρ b*(1-actualBulkOccupancy b)*‖actualVacancyLocalExpansion ρ s x y b‖^2)=
      ‖actualVacancyLocalEmpty ρ s x y‖^2+‖actualVacancyLocalOccupied ρ s x y‖^2:=by
  rw [←actualVacancyLocalParseval ρ s hs hχ]
  simp_rw [←actualVacancyPhysicalLocal ρ s hs hχ]
  apply Finset.sum_congr rfl
  intro b _
  cases b <;> simp [actualBulkOccupancy] <;> ring

#print axioms actualVacancyPhysicalLocal
#print axioms actualVacancyPhysicalLocalSquare
end
end ASEPTwoPin
