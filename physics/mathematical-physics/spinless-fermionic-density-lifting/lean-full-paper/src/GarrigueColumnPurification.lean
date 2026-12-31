import GarrigueColumnPurificationEmbedding

noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter
namespace GarrigueFull
variable {X ι:Type*} [MeasurableSpace X] {μ:Measure X} [DecidableEq ι]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:ι=>ℂ) 2
local notation "P" => Lp K 2 μ
local notation "A" => lp (fun _:ι=>L) 2

def purifyCoordCLM (i:ι) : K→L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun:=fun u=>u i
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl } 1
    (fun u=>by simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) u i)

def purifyCoord (i:ι) : P→L[ℂ] L := (purifyCoordCLM i).compLpL 2 μ

theorem purifyCoord_ae (i:ι) (f:P) : (purifyCoord i f:X→ℂ)=ᵐ[μ] (fun x=>f x i) :=
  (purifyCoordCLM i).coeFn_compLpL f

theorem purifyCoord_single (i j:ι) (f:L) :
    purifyCoord i (purifySingleCLM j f)=if i=j then f else 0 := by
  apply Lp.ext
  filter_upwards [purifyCoord_ae i (purifySingleCLM j f),purifySingle_ae j f,Lp.coeFn_zero ℂ 2 μ] with x h₁ h₂ h₃
  rw [h₁,h₂]
  by_cases h:i=j
  · subst j
    simp
  · rw [if_neg h,lp.single_apply_ne _ _ _ h]
    exact h₃.symm

theorem purify_summable (a:A) : Summable (fun i=>purifySingleCLM i (a i)) :=
  purifySingle_orthogonal.summable_iff_norm_sq_summable a |>.mpr (hilbertColumn_summable a)

def purifyColumns (a:A) : P := ∑' i,purifySingleCLM i (a i)

theorem purifyColumns_coord (a:A) (i:ι) : purifyCoord i (purifyColumns a)=a i := by
  unfold purifyColumns
  rw [(purifyCoord i).map_tsum (purify_summable a)]
  simp_rw [purifyCoord_single]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [Ne.symm hj]

#print axioms purifyCoord_single
#print axioms purify_summable
#print axioms purifyColumns_coord
end GarrigueFull
