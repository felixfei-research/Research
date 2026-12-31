import GarriguePurificationAECoordinates

noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace GarrigueFull
variable {X κ:Type*} [MeasurableSpace X] {μ:Measure X} [Countable κ] [DecidableEq κ]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "A" => lp (fun _:κ=>L) 2

theorem purifyColumns_permute (a:A) (T:X→X) (hT:Measure.QuasiMeasurePreserving T μ μ) (c:ℝ)
    (h:∀ i:κ,∀ᵐ x ∂μ,a i (T x)=c • a i x) :
    ∀ᵐ x ∂μ,purifyColumns a (T x)=c • purifyColumns a x := by
  have he:=purifyColumns_apply_ae a
  have hA:=ae_all_iff.mpr h
  filter_upwards [he,hT.ae he,hA] with x hx hy hz
  apply lp.ext
  funext i
  change purifyColumns a (T x) i=c • purifyColumns a x i
  rw [hy,hx,hz]

#print axioms purifyColumns_permute
end GarrigueFull
