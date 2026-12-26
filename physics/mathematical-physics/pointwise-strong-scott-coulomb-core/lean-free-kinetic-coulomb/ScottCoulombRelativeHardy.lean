import ScottActualSingularHardy
import ScottKatoRellichGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal LinearPMap
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
variable {Ω:Type*} [MeasurableSpace Ω]
variable (μ:Measure Ω) [SFinite μ]
local notation "L" => Lp V 2 (μ.prod (volume:Measure Space))
set_option maxHeartbeats 1000000

/-- The actual translated Coulomb weight is a symmetric multiplication
operator on every kinetic graph domain on which its product Hardy estimate
gives L² membership, with no boundedness of the weight required. -/
def coulombWeightMap {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)(w:Ω×Space→ℝ)
    (hmem:∀ u:A.domain,MemLp (fun z=>w z • J (u:H) z) 2 (μ.prod volume)) :
    A.domain→ₗ[ℂ] H where
  toFun u:=J.symm ((hmem u).toLp _)
  map_add' u v:=by
    rw [←map_add]
    congr 1
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    have he:=Lp.coeFn_add (J (u:H)) (J (v:H))
    filter_upwards [he] with z hz
    change w z • J ((u:H)+(v:H)) z=w z • J (u:H) z+w z • J (v:H) z
    rw [map_add,hz,Pi.add_apply,smul_add]
  map_smul' a u:=by
    rw [←map_smul]
    congr 1
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    have he:=Lp.coeFn_smul a (J (u:H))
    filter_upwards [he] with z hz
    change w z • J (a • (u:H)) z=a • (w z • J (u:H) z)
    rw [map_smul,hz,Pi.smul_apply,smul_comm]

theorem coulomb_weight_symmetric {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)(w:Ω×Space→ℝ)
    (hmem:∀ u:A.domain,MemLp (fun z=>w z • J (u:H) z) 2 (μ.prod volume))
    (u v:A.domain):
    ⟪coulombWeightMap μ A J w hmem u,(v:H)⟫_ℂ=
    ⟪(u:H),coulombWeightMap μ A J w hmem v⟫_ℂ:=by
  rw [←J.inner_map_map,←J.inner_map_map]
  change ⟪J (J.symm ((hmem u).toLp _)),J (v:H)⟫_ℂ=
    ⟪J (u:H),J (J.symm ((hmem v).toLp _))⟫_ℂ
  rw [J.apply_symm_apply,J.apply_symm_apply,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hmem u),MemLp.coeFn_toLp (hmem v)] with z hz hu
  rw [hz,hu]
  change ⟪(w z:ℂ) • J (u:H) z,J (v:H) z⟫_ℂ=
    ⟪J (u:H) z,(w z:ℂ) • J (v:H) z⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

/-- Actual coordinate graph witness for each Coulomb interaction: after
unitary relabeling, the relative coordinate is a three-dimensional tag.
The component kinetic pairing is bounded by the full kinetic form. -/
structure CoulombCoordinateGraph {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)(u:A.domain):Prop where
  witness:∃ (T:Ω×Space→V)(seq:ℕ→Ω→Space→V),
    MemLp T 2 (μ.prod volume) ∧
    (∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y)) ∧
    (∀ n,MemLp (fun z:Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume)) ∧
    (∀ n,MemLp (fun z:Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume)) ∧
    Tendsto (fun n=>∫ z:Ω×Space,‖seq n z.1 z.2-J (u:H) z‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ z:Ω×Space,‖realNegLap (seq n z.1) z.2-T z‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    (∫ z:Ω×Space,⟪J (u:H) z,T z⟫_ℝ ∂μ.prod volume)≤(⟪(u:H),A u⟫_ℂ).re

theorem c_coordinate_hardy {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)(u:A.domain)
    (h:CoulombCoordinateGraph μ A J u)(c:Ω→Space)(hc:Measurable c):
    MemLp (fun z=>actualHardyWeight 0 c z • J (u:H) z) 2 (μ.prod volume) ∧
    (∫ z:Ω×Space,‖actualHardyWeight 0 c z • J (u:H) z‖^2 ∂μ.prod volume)≤4*(⟪(u:H),A u⟫_ℂ).re:=by
  obtain ⟨T,seq,hT,hC,hSeq,hSeqT,hErr,hTErr,henergy⟩:=h.witness
  have hH:=actual_singular_hardy_graph μ (J (u:H)) T seq (Lp.memLp _) hT hC hSeq hSeqT hErr hTErr c hc
  exact ⟨hH.1,hH.2.trans (mul_le_mul_of_nonneg_left henergy (by norm_num))⟩

def actualCoulombTerm {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)(c:Ω→Space)(hc:Measurable c)
    (h:∀ u:A.domain,CoulombCoordinateGraph μ A J u):A.domain→ₗ[ℂ] H:=
  coulombWeightMap μ A J (actualHardyWeight 0 c) (fun u=>(c_coordinate_hardy μ A J u (h u) c hc).1)

theorem actual_coulomb_term_relative_sq {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:H→ₗ.[ℂ] H)(J:H≃ₗᵢ[ℂ] L)(c:Ω→Space)(hc:Measurable c)
    (h:∀ u:A.domain,CoulombCoordinateGraph μ A J u)(u:A.domain):
    ‖actualCoulombTerm μ A J c hc h u‖^2≤4*(‖(u:H)‖*‖A u‖):=by
  unfold actualCoulombTerm coulombWeightMap
  simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearIsometryEquiv.norm_map]
  rw [real_l2_norm_sq_physical]
  have hH:=(c_coordinate_hardy μ A J u (h u) c hc).2
  have hcs:(⟪(u:H),A u⟫_ℂ).re≤‖(u:H)‖*‖A u‖:=re_inner_le_norm (𝕜:=ℂ) _ _
  exact hH.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))

end
end ScottFourier
#print axioms ScottFourier.c_coordinate_hardy
#print axioms ScottFourier.coulomb_weight_symmetric
#print axioms ScottFourier.actual_coulomb_term_relative_sq
