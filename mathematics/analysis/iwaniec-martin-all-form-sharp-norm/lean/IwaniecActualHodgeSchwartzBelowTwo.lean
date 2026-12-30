import IwaniecActualHodgeL2BelowTwo
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
variable (p q:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
variable (hpq:p.HolderConjugate q) (hq:2<q)
local notation "L" => Lp W (ENNReal.ofReal p) (volume:Measure V)

def actualHodgeSchwartzBelow (f:S) : L :=
  (Classical.choose (actual_Hodge_L2_memLp_below_bound p q hpq hq f (f.memLp _ _) (f.memLp 2 volume))).toLp _

theorem actual_Hodge_Schwartz_below_ae (f:S) :
    actualHodgeSchwartzBelow p q hpq hq f=ᵐ[volume] actualHodgeL2 (f.toLp 2 volume) :=
  (Classical.choose (actual_Hodge_L2_memLp_below_bound p q hpq hq f (f.memLp _ _) (f.memLp 2 volume))).coeFn_toLp

theorem actual_Hodge_Schwartz_below_bound (f:S) :
    ‖actualHodgeSchwartzBelow p q hpq hq f‖≤(q-1)*‖f.toLp (ENNReal.ofReal p) volume‖ :=
  Classical.choose_spec (actual_Hodge_L2_memLp_below_bound p q hpq hq f (f.memLp _ _) (f.memLp 2 volume))

def actualHodgeSchwartzBelowLinear : S→ₗ[ℂ]L where
  toFun:=actualHodgeSchwartzBelow p q hpq hq
  map_add' f g := by
    apply Lp.ext
    have hF : (actualHodgeL2 ((f+g).toLp 2 volume))=
        actualHodgeL2 (f.toLp 2 volume)+actualHodgeL2 (g.toLp 2 volume) := by
      change actualHodgeL2 ((SchwartzMap.toLpCLM ℂ W 2 volume) (f+g))=_
      rw [map_add,map_add]
      rfl
    filter_upwards [actual_Hodge_Schwartz_below_ae p q hpq hq (f+g),actual_Hodge_Schwartz_below_ae p q hpq hq f,
      actual_Hodge_Schwartz_below_ae p q hpq hq g,Lp.coeFn_add (actualHodgeSchwartzBelow p q hpq hq f)
        (actualHodgeSchwartzBelow p q hpq hq g),Lp.coeFn_add (actualHodgeL2 (f.toLp 2 volume))
        (actualHodgeL2 (g.toLp 2 volume))] with x h1 h2 h3 h4 h5
    rw [h1,hF,h5,h4]
    simp only [Pi.add_apply,h2,h3]
  map_smul' a f := by
    apply Lp.ext
    have hF : (actualHodgeL2 ((a•f).toLp 2 volume))=a•actualHodgeL2 (f.toLp 2 volume) := by
      change actualHodgeL2 ((SchwartzMap.toLpCLM ℂ W 2 volume) (a•f))=_
      rw [map_smul,map_smul]
      rfl
    filter_upwards [actual_Hodge_Schwartz_below_ae p q hpq hq (a•f),actual_Hodge_Schwartz_below_ae p q hpq hq f,
      Lp.coeFn_smul a (actualHodgeSchwartzBelow p q hpq hq f),Lp.coeFn_smul a (actualHodgeL2 (f.toLp 2 volume))]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply,h1,hF,h4,h3]
    simp only [Pi.smul_apply, h2,RingHom.id_apply]

#print axioms IwaniecMartin.actualHodgeSchwartzBelow
#print axioms IwaniecMartin.actual_Hodge_Schwartz_below_ae
#print axioms IwaniecMartin.actual_Hodge_Schwartz_below_bound
#print axioms IwaniecMartin.actualHodgeSchwartzBelowLinear
end IwaniecMartin
