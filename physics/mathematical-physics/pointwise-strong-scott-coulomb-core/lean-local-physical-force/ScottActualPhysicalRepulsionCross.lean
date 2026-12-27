import ScottPhysicalRepulsionCrossBridge

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "L'" => Lp (SpinSpace n s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
local notation "A'" => actualFreeKinetic (H:=SpinSpace n s) (d:=(k+3)+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1500000

def ionicInclusionIsometry (idx:Fin (k+3)≃Fin n×Fin 3):fermionicSector (s:=s) idx→ₗᵢ[ℂ] F where
  toLinearMap:=(ionicInclusion (s:=s) idx).toLinearMap
  norm_map' _:=rfl

/-- True nonnegative singular repulsion cross term for the actual
spin-resolved physical cutoff Bochner graph. This includes the
physical slice and product-integrability argument, not an assumed
positivity or product-graph approximation. -/
theorem actual_physical_cutoff_repulsive_cross (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(ha:0≤a)(t:Fin s)(u:(A).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx))
    (b:Space 3→ℝ)(hb:ContDiff ℝ ∞s b){D Lb:ℝ}
    (hB:ScottFourier.TagCutoff b D)(hLb:0≤Lb)(hL:∀ x,|ScottFourier.tagLaplacian b x|≤Lb)
    (Tb:Space 3→fermionicSector (s:=s) idx)(seq:ℕ→Space 3→fermionicSector (s:=s) idx)
    (h:letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
      ScottFourier.TagGraphApprox (fun x=>b x • curriedIonicFieldMap e idx t (u:L) x) Tb seq):
    0≤(∫ x:Space 3,⟪Tb x,b x • curriedIonicFieldMap e idx t (actualTagRepulsionMap e idx a u) x⟫_ℂ).re:=by
  let J:=curriedIonicFieldMap e idx t
  let U:=J (u:L)
  let W:=J (actualTagRepulsionMap e idx a u)
  let I:=ionicInclusionIsometry (s:=s) idx
  let q:(A').domain:=⟨(spinTagSelect (n:=n) t).compLpL 2 volume (u:L),
    coefficient_free_domain (spinTagSelect t) u⟩
  have hq:physicalTaggedCurry (H:=SpinSpace n s) e (q:L')=(ionicInclusion (s:=s) idx).compLpL 2 volume U:=
    (physical_ionic_embed_curry e idx t (u:L) hu).symm
  have hU:(fun x=>I (U x))=ᵐ[volume] physicalTaggedCurry (H:=SpinSpace n s) e (q:L'):=by
    rw [hq]
    exact ((ionicInclusion (s:=s) idx).coeFn_compLpL U).symm
  exact actual_physical_repulsion_cross_bridge e q I U W (Lp.memLp W) (fun a b=>rfl) hU
    b hb hB hLb hL Tb seq h ha (fun y j=>electronPosition idx y j) (electron_position_measurable idx)
    (actual_physical_cutoff_repulsion_rep e idx a t u hu b)

end
end ScottKinetic
#print axioms ScottKinetic.actual_physical_cutoff_repulsive_cross
