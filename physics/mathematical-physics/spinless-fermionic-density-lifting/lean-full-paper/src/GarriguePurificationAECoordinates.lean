import GarrigueColumnPurificationOnto

noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace GarrigueFull
variable {X κ:Type*} [MeasurableSpace X] {μ:Measure X} [Countable κ] [DecidableEq κ]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "A" => lp (fun _:κ=>L) 2

theorem purifyColumns_apply_ae (a:A) : ∀ᵐ x ∂μ,∀ j:κ,purifyColumns a x j=a j x :=
  ae_all_iff.mpr fun i=>by
    simpa only [purifyColumns_coord] using (purifyCoord_ae i (purifyColumns a)).symm

#print axioms purifyColumns_apply_ae
end GarrigueFull
