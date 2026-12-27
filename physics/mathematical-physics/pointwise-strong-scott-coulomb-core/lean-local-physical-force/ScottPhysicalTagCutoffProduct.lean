import ScottCurriedPhysicalGraphApprox

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1200000

def physicalTagCutoffField (e:Fin (d+3)≃Fin d⊕Fin 3)(b:Space 3→ℝ)(f:Space (d+3)→H)(z:Space (d+3)):H:=
  b (physicalCoordinateSplit e z).2 • f z

theorem physical_tag_cutoff_smooth (e:Fin (d+3)≃Fin d⊕Fin 3)(b:Space 3→ℝ)(f:Space (d+3)→H)
    (hb:ContDiff ℝ ∞s b)(hf:ContDiff ℝ ∞s f):
    ContDiff ℝ ∞s (physicalTagCutoffField e b f):=by
  let J:Space (d+3)→ₗ[ℝ] Space 3 := {
    toFun z:=WithLp.toLp 2 (fun j=>z (e.symm (.inr j)))
    map_add' x y:=by ext j; rfl
    map_smul' c x:=by ext j; rfl }
  have hJ:∀ z:Space (d+3),J z=(physicalCoordinateSplit e z).2:=by
    intro z
    ext j
    simp [J,physicalCoordinateSplit,MeasurableEquiv.prodCongr,MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,EuclideanSpace.coe_measurableEquiv,EuclideanSpace.coe_measurableEquiv_symm]
  have h1:ContDiff ℝ ∞s (fun z:Space (d+3)=>(physicalCoordinateSplit e z).2):=by
    rw [show (fun z:Space (d+3)=>(physicalCoordinateSplit e z).2)=J from funext (fun z=>(hJ z).symm)]
    exact J.toContinuousLinearMap.contDiff
  exact (hb.comp h1).smul hf

theorem physical_tag_cutoff_compact (e:Fin (d+3)≃Fin d⊕Fin 3)(b:Space 3→ℝ)(f:Space (d+3)→H)
    (hf:HasCompactSupport f):HasCompactSupport (physicalTagCutoffField e b f):=
  hf.smul_left

/-- Multiplication by the actual tag-only cutoff commutes with the
literal smooth physical fibre and its Bochner L² representative. -/
theorem compact_spectator_tag_cutoff (e:Fin (d+3)≃Fin d⊕Fin 3)(b:Space 3→ℝ)(f:Space (d+3)→H)
    (hb:ContDiff ℝ ∞s b)(hf:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    compactSpectatorLp e (physicalTagCutoffField e b f)
      ((contDiff_infty.mp (physical_tag_cutoff_smooth e b f hb hf)) 2)
      (physical_tag_cutoff_compact e b f hs)=
    fun x=>b x • compactSpectatorLp e f ((contDiff_infty.mp hf) 2) hs x:=by
  funext x
  apply Lp.ext
  have h1:compactSpectatorLp e (physicalTagCutoffField e b f)
      ((contDiff_infty.mp (physical_tag_cutoff_smooth e b f hb hf)) 2)
      (physical_tag_cutoff_compact e b f hs) x=ᵐ[volume] spectatorSlice e (physicalTagCutoffField e b f) x:=
    ((spectator_slice_smooth e (physicalTagCutoffField e b f) ((contDiff_infty.mp (physical_tag_cutoff_smooth e b f hb hf)) 2) x).continuous.memLp_of_hasCompactSupport (spectator_slice_support e (physicalTagCutoffField e b f) (physical_tag_cutoff_compact e b f hs) x)).coeFn_toLp
  have h2:compactSpectatorLp e f ((contDiff_infty.mp hf) 2) hs x=ᵐ[volume] spectatorSlice e f x:=
    ((spectator_slice_smooth e f ((contDiff_infty.mp hf) 2) x).continuous.memLp_of_hasCompactSupport (spectator_slice_support e f hs x)).coeFn_toLp
  filter_upwards [h1,h2,Lp.coeFn_smul (b x) (compactSpectatorLp e f ((contDiff_infty.mp hf) 2) hs x)] with y h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2]
  unfold spectatorSlice physicalTagCutoffField
  rw [show physicalCoordinateSplit e (sliceEmbed e y x)=(y,x) from (physicalCoordinateSplit e).apply_symm_apply _]

end
end ScottKinetic
#print axioms ScottKinetic.physical_tag_cutoff_smooth
#print axioms ScottKinetic.compact_spectator_tag_cutoff
