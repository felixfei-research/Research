import LondonActualPhysicalDefectCross

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

def londonIonicElectronCount (home:J→Option I)(i:I):ℕ:=
  (Finset.univ.filter (fun j=>home j=some i)).card

def londonDefectGroup (home:J→Option I)(c:I⊕J):Finset (I⊕J):=
  Finset.univ.filter (fun a=>londonDefectCell home a=c)

theorem actual_london_ionic_group_card (home:J→Option I)(i:I):
    (londonDefectGroup home (Sum.inl i)).card=1+londonIonicElectronCount home i:=by
  unfold londonDefectGroup londonIonicElectronCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type]
  have H:(∑j:J,if londonDefectCell home (Sum.inr j)=Sum.inl i then 1 else 0)=
      (Finset.univ.filter (fun j=>home j=some i)).card:=by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    cases h:home j <;> simp [londonDefectCell,h]
  rw [H]
  simp [londonDefectCell]

theorem actual_london_exterior_group (home:J→Option I)(j:J):
    londonDefectGroup home (Sum.inr j)=(if home j=none then {Sum.inr j} else ∅):=by
  ext a
  cases a with
  | inl i=>by_cases h:home j=none <;> simp [londonDefectGroup,londonDefectCell,h]
  | inr k=>
    by_cases h:k=j
    · subst k
      cases H:home j <;> simp [londonDefectGroup,londonDefectCell,H]
    · cases H:home k <;> by_cases h':home j=none <;>
        simp [londonDefectGroup,londonDefectCell,H,h',h]

theorem actual_london_constant_group_radius
    {K:Type*}[Fintype K][DecidableEq K](ζ:E→ℝ)(w:K→ℝ)(x:K→E)(R:K→ℝ)(T:Finset K)(r:ℝ)
    (hR:∀a∈T,R a=r):
    londonSignedDensity ζ w x R T=londonSignedDensity ζ w x (fun _=>r) T:=by
  funext u
  unfold londonSignedDensity
  apply Finset.sum_congr rfl
  intro a ha
  rw [hR a ha]

/-- Actual sum of the artificial ionic and exterior smear energies,
with genuine label counts and no assumed self-energy inequality. -/
theorem actual_london_physical_defect_self_ledger
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (y:I→E)(z:J→E)(home:J→Option I)(R:I→ℝ){U:ℝ}(hR:∀i,0<R i)(hU:0<U):
    let x:=londonDefectLocation y z
    let rr:=londonDefectRadius home R U
    let C:=1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)
    (∑c:I⊕J,londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x rr (londonDefectGroup home c)))≤
    (∑i:I,C*((londonIonicElectronCount home i:ℝ)+1)^2/(R i))+
      C/U*(Fintype.card {j:J//home j=none}:ℝ):=by
  classical
  let x:=londonDefectLocation y z
  let rr:=londonDefectRadius home R U
  let C:=1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)
  let D:=fun c:I⊕J=>londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x rr (londonDefectGroup home c))
  change (∑c:I⊕J,D c)≤_
  have hW(a:I⊕J):|londonDefectWeight a|≤1:=by cases a <;> norm_num [londonDefectWeight]
  have hI(i:I):D (Sum.inl i)≤C*((londonIonicElectronCount home i:ℝ)+1)^2/R i:=by
    unfold D
    have hRR:∀a∈londonDefectGroup home (Sum.inl i),rr a=R i:=by
      intro a ha
      have h:= (Finset.mem_filter.mp ha).2
      cases a with
      | inl k=>have H:k=i:=by simpa [londonDefectCell] using h
               subst k;rfl
      | inr j=>cases H:home j with
               | none=>simp [londonDefectCell,H] at h
               | some k=>have H1:k=i:=by simpa [londonDefectCell,H] using h
                         subst k
                         simp [rr,londonDefectRadius,H]
    rw [actual_london_constant_group_radius ζ londonDefectWeight x rr _ (R i) hRR]
    have H:=actual_london_physical_group_self_bound μ hDim ζ hζ hζint hMass hPos hB hCap x londonDefectWeight hW
      (hR i) (londonDefectGroup home (Sum.inl i))
    rw [actual_london_ionic_group_card, Nat.cast_add,Nat.cast_one] at H
    exact H.trans_eq (by unfold C;ring)
  have hE(j:J):D (Sum.inr j) ≤ (if home j=none then C/U else 0):=by
    unfold D
    rw [actual_london_exterior_group]
    by_cases h:home j=none
    · rw [if_pos h,if_pos h]
      have hRR:∀a∈({Sum.inr j}:Finset (I⊕J)),rr a=U:=by
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        simp [rr,londonDefectRadius,h]
      rw [actual_london_constant_group_radius ζ londonDefectWeight x rr _ U hRR]
      have H:=actual_london_physical_group_self_bound μ hDim ζ hζ hζint hMass hPos hB hCap x londonDefectWeight hW
        hU ({Sum.inr j}:Finset (I⊕J))
      simpa [C] using H
    · rw [if_neg h,if_neg h]
      unfold londonCoulombEnergy londonSignedDensity
      simp
  rw [Fintype.sum_sum_type]
  have H1:=(Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hI i))
  have H2:=(Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hE j))
  have H3:(∑j:J,if home j=none then C/U else 0)=C/U*(Fintype.card {j:J//home j=none}:ℝ):=by
    rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
    simp [nsmul_eq_mul,mul_comm]
  rw [H3] at H2
  exact add_le_add H1 H2

#print axioms actual_london_ionic_group_card
#print axioms actual_london_exterior_group
#print axioms actual_london_constant_group_radius
#print axioms actual_london_physical_defect_self_ledger
end
end LondonLower
