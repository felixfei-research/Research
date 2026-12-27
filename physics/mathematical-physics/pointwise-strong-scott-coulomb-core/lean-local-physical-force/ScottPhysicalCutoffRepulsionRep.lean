import ScottLiteralCutoffRepulsionCross
import ScottActualSelectedTagGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1100000

theorem physical_repulsion_smoothed_zero_eq (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(y:Space (k+3))(x:Space 3):
    a*remoteRepulsion idx y x=ScottFourier.productSmoothedRepulsion a 0
      (fun y j=>electronPosition idx y j) (y,x):=by
  unfold remoteRepulsion ScottFourier.productSmoothedRepulsion ScottFourier.finiteSmoothedRepulsion
    ScottFourier.smoothedCoulomb ScottFourier.coulombR
  rw [Finset.mul_sum]
  simp only [zero_pow (by norm_num:2≠0),zero_add,Real.sqrt_sq (norm_nonneg _),mul_one_div]

theorem actual_literal_cutoff_repulsion_rep_bridge (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(t:Fin s)
    (U:P)(g w:Space 3→F)(b:Space 3→ℝ)
    (hg:∀ᵐ x ∂(volume:Measure (Space 3)),∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      g x=hU.toLp _)
    (hw:∀ᵐ x ∂(volume:Measure (Space 3)),
      ∃ hm:MemLp (fun y=>(a*remoteRepulsion idx y x) • spinTagSelect t (U (y,x))) 2 volume,
        w x=hm.toLp _):
    ∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space (k+3))),
      (b x • w x) y=ScottFourier.productSmoothedRepulsion a 0
        (fun y j=>electronPosition idx y j) (y,x) • (b x • g x) y:=by
  filter_upwards [hg,hw] with x hg hw
  obtain ⟨hU,hg⟩:=hg
  obtain ⟨hW,hw⟩:=hw
  rw [hg,hw]
  filter_upwards [Lp.coeFn_smul (b x) (hU.toLp _),Lp.coeFn_smul (b x) (hW.toLp _),
    hU.coeFn_toLp,hW.coeFn_toLp] with y h1 h2 h3 h4
  rw [h1,h2,Pi.smul_apply,Pi.smul_apply,h3,h4,←physical_repulsion_smoothed_zero_eq]
  exact smul_comm _ _ _

/-- The actual embedded physical cutoff repulsion has the exact literal
Coulomb multiplication on each spectator fibre, with no sign approximation. -/
theorem actual_physical_cutoff_repulsion_rep (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(t:Fin s)(u:(A).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx))(b:Space 3→ℝ):
    let J:=curriedIonicFieldMap e idx t
    let g:=fun x=>((J (u:L) x:fermionicSector (s:=s) idx):F)
    let w:=fun x=>((J (actualTagRepulsionMap e idx a u) x:fermionicSector (s:=s) idx):F)
    ∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space (k+3))),
      (b x • w x) y=ScottFourier.productSmoothedRepulsion a 0
        (fun y j=>electronPosition idx y j) (y,x) • (b x • g x) y:=by
  intro J g w
  let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e (u:L)
  exact actual_literal_cutoff_repulsion_rep_bridge idx a t U g w b
    (curried_ionic_value_actual_fiber e idx t (u:L) hu)
    (curried_tag_repulsion_actual_fiber e idx a t u hu)

end
end ScottKinetic
#print axioms ScottKinetic.actual_physical_cutoff_repulsion_rep
