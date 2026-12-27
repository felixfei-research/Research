import ScottNegativeEigenForceData

namespace ScottKinetic
noncomputable section
open ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=ℂ) (d:=3)
local instance : InnerProductSpace ℝ ℂ:=InnerProductSpace.complexToReal
set_option maxHeartbeats 700000

theorem hydrogen_tag_hardy (u:(B).domain)(c:X):
    MemLp (fun x=>tagHardyWeight 0 c x • (u:L) x) 2 volume ∧
    (∫ x:X,‖tagHardyWeight 0 c x • (u:L) x‖^2)≤4*(⟪(u:L),B u⟫_ℂ).re:=by
  obtain ⟨seq,h⟩:=actual_free_tag_graph_approx u
  have H:=actual_tag_singular_hardy (u:L) (B u) seq h.hU h.hT h.smooth h.mem h.memT h.err h.errT c
  have he:(∫ x:X,⟪(u:L) x,(B u) x⟫_ℝ)=(⟪(u:L),B u⟫_ℂ).re:=by
    rw [L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜:=ℂ) (u:L) (B u))
  rw [he] at H
  exact H

/-- Literal one-body Coulomb multiplier on the actual Fourier H²
domain; constructed by genuine Hardy membership. -/
def hydrogenCoulombMap (c:X):(B).domain→ₗ[ℂ] L where
  toFun u:=((hydrogen_tag_hardy u c).1).toLp _
  map_add' u v:=by
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_add (u:L) (v:L)] with x hx
    change tagHardyWeight 0 c x • ((u:L)+(v:L)) x=
      tagHardyWeight 0 c x • (u:L) x+tagHardyWeight 0 c x • (v:L) x
    rw [hx,Pi.add_apply,smul_add]
  map_smul' a u:=by
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_smul a (u:L)] with x hx
    change tagHardyWeight 0 c x • (a • (u:L)) x=a • (tagHardyWeight 0 c x • (u:L) x)
    rw [hx,Pi.smul_apply,smul_comm]

theorem hydrogen_coulomb_map_ae (c:X)(u:(B).domain):
    hydrogenCoulombMap c u=ᵐ[volume] fun x=>tagHardyWeight 0 c x • (u:L) x:=
  ((hydrogen_tag_hardy u c).1).coeFn_toLp

/-- Actual one-body charge-z nucleus-c Hamiltonian. The model h_H
is exactly z=1, c=0. -/
def actualHydrogenHamiltonian (z:ℝ)(c:X):L→ₗ.[ℂ] L:=
  spectatorPerturbation B ((-(z:ℂ)) • hydrogenCoulombMap c)

theorem actual_hydrogen_eigen_ae (z:ℝ)(c:X)(u:(actualHydrogenHamiltonian z c).domain)
    (μ:ℝ)(he:actualHydrogenHamiltonian z c u=(-(μ:ℂ)) • (u:L)):
    ∀ᵐ x ∂(volume:Measure X),
      B ⟨(u:L),u.property⟩ x+μ • (u:L) x=
        tagNuclearPotential (fun _ :Unit=>z) (fun _=>c) x • (u:L) x:=by
  let v:(B).domain:=⟨(u:L),u.property⟩
  let P:=hydrogenCoulombMap c v
  have he':B v+(-(z:ℂ)) • P=(-(μ:ℂ)) • (v:L):=he
  have hE: B v=(z:ℂ) • P+(-(μ:ℂ)) • (v:L):=by
    rw [neg_smul,←sub_eq_add_neg] at he'
    exact sub_eq_iff_eq_add.mp he' |>.trans (add_comm _ _)
  filter_upwards [hydrogen_coulomb_map_ae c v,Lp.coeFn_add ((z:ℂ) • P) ((-(μ:ℂ)) • (v:L)),
    Lp.coeFn_smul (z:ℂ) P,Lp.coeFn_smul (-(μ:ℂ)) (v:L)] with x hP hA hz hμ
  rw [hE,hA,Pi.add_apply,hz,hμ,Pi.smul_apply,Pi.smul_apply,hP]
  change (z:ℂ) • (tagHardyWeight 0 c x • (v:L) x)+(-(μ:ℂ)) • (v:L) x+μ • (v:L) x=_
  change (z:ℂ)*(((tagHardyWeight 0 c x:ℝ):ℂ)*((v:L) x))+(-(μ:ℂ))*((v:L) x)+(μ:ℂ)*((v:L) x)=
    ((tagNuclearPotential (fun _ :Unit=>z) (fun _=>c) x:ℝ):ℂ)*((u:L) x)
  simp [tagNuclearPotential]
  push_cast
  change (z:ℂ)*((tagHardyWeight 0 c x:ℂ)*(v:L) x)=
    (z:ℂ)*(tagHardyWeight 0 c x:ℂ)*(v:L) x
  ring

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_tag_hardy
#print axioms ScottKinetic.hydrogen_coulomb_map_ae
#print axioms ScottKinetic.actual_hydrogen_eigen_ae
