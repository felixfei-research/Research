import LondonActualTensorPairPhysicalExpectation
namespace LondonLower
noncomputable section
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

abbrev LondonTensorH:=EuclideanSpace ℝ ((s:S)→Option (I s))

def londonSectorMask {α:Type*}[DecidableEq α](exc:Bool)(i:Option α):ℝ:=if exc then londonExcMask i else londonVacMask i

def londonTensorSector (s t:S)(b c:Bool)(v:LondonTensorH I):LondonTensorH I:=
  londonTensorMask (fun s=>Option (I s)) s (londonSectorMask b)
    (londonTensorMask (fun s=>Option (I s)) t (londonSectorMask c) v)

lemma london_sector_apply (s t:S)(b c:Bool)(v:LondonTensorH I)(p:(s:S)→Option (I s)):
    londonTensorSector I s t b c v p=londonSectorMask b (p s)*(londonSectorMask c (p t)*v p):=rfl

lemma london_sector_partition (s t:S)(v:LondonTensorH I):
    londonTensorSector I s t false false v+
    londonTensorSector I s t false true v+
    londonTensorSector I s t true false v+
    londonTensorSector I s t true true v=v:=by
  apply PiLp.ext;intro p
  change londonTensorSector I s t false false v p+londonTensorSector I s t false true v p+
    londonTensorSector I s t true false v p+londonTensorSector I s t true true v p=v p
  simp only [london_sector_apply,londonSectorMask,if_false,if_true,londonExcMask,londonVacMask]
  by_cases A:p s=none <;> by_cases B:p t=none <;> simp [A,B]

lemma london_sector_norm_first (s t:S)(c:Bool)(v:LondonTensorH I):
    ‖londonTensorSector I s t true c v‖≤‖londonTensorExcited I s v‖:=by
  have H:londonTensorSector I s t true c v=
    londonTensorMask (fun s=>Option (I s)) t (londonSectorMask c) (londonTensorExcited I s v):=by
    apply PiLp.ext;intro p
    change londonExcMask (p s)*(londonSectorMask c (p t)*v p)=londonSectorMask c (p t)*(londonExcMask (p s)*v p)
    ring
  rw [H]
  exact london_tensor_mask_norm (fun s=>Option (I s)) t _ (fun i=>by cases c <;> cases i <;> simp [londonSectorMask,londonExcMask,londonVacMask]) _

lemma london_sector_norm_second (s t:S)(b:Bool)(v:LondonTensorH I):
    ‖londonTensorSector I s t b true v‖≤‖londonTensorExcited I t v‖:=by
  exact london_tensor_mask_norm (fun s=>Option (I s)) s _ (fun i=>by cases b <;> cases i <;> simp [londonSectorMask,londonExcMask,londonVacMask]) _

/-- Matrix elements between sectors vanish when either physical site
is vacuum on both sides. This is the two-site lifting of the exact
Newton cancellation, not a norm estimate. -/
lemma london_tensor_residual_sector_zero (s t:S)(hst:s≠t)
    (A:(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (hS:∀i j,A (none,i) (none,j)=0)(hT:∀i j,A (i,none) (j,none)=0)
    (b c d e:Bool)(h:(b=false ∧ d=false)∨(c=false∧e=false))(v:LondonTensorH I):
    ⟪londonTensorSector I s t b c v,londonFiniteTensorPairOperator (fun s=>Option (I s)) s t A (londonTensorSector I s t d e v)⟫_ℝ=0:=by
  rw [london_tensor_pair_expectation (fun s=>Option (I s)) s t hst]
  apply Finset.sum_eq_zero;intro p _
  apply Finset.sum_eq_zero;intro q _
  simp only [london_sector_apply]
  rcases h with ⟨hb,hd⟩|⟨hc,he⟩
  · subst b;subst d
    simp only [londonSectorMask,if_false,londonVacMask]
    by_cases hp:p s=none <;> by_cases hq:q s=none <;> simp [hp,hq,hS]
  · subst c;subst e
    simp only [londonSectorMask,if_false,londonVacMask]
    by_cases hp:p t=none <;> by_cases hq:q t=none <;> simp [hp,hq,hT]

/-- Noncreation remainder from true two-site residual compression
is bounded by local excitation masses. No dimension-dependent
number of modes appears. The vacuum-to-double-excitation pair
term is retained separately for exact Fock square completion. -/
theorem actual_london_tensor_residual_noncreation (s t:S)(hst:s≠t)
    (A:(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (hSym:∀i j,A i j=A j i)
    (hS:∀i j,A (none,i) (none,j)=0)(hT:∀i j,A (i,none) (j,none)=0)
    {C:ℝ}(hC:0≤C)(hNorm:∀f:Option (I s)×Option (I t)→ℝ,
      (∑i:Option (I s)×Option (I t),(∑j:Option (I s)×Option (I t),A i j*f j)^2)≤C^2*∑i:Option (I s)×Option (I t),(f i)^2)
    (v:LondonTensorH I):
    let M:=londonFiniteTensorPairOperator (fun s=>Option (I s)) s t A
    |⟪v,M v⟫_ℝ-2*⟪londonTensorSector I s t false false v,M (londonTensorSector I s t true true v)⟫_ℝ|≤
      7*C*(‖londonTensorExcited I s v‖^2+‖londonTensorExcited I t v‖^2):=by
  intro M
  let v00:=londonTensorSector I s t false false v
  let v01:=londonTensorSector I s t false true v
  let v10:=londonTensorSector I s t true false v
  let v11:=londonTensorSector I s t true true v
  let Q:=‖londonTensorExcited I s v‖^2+‖londonTensorExcited I t v‖^2
  have hSymM(u w:LondonTensorH I):⟪u,M w⟫_ℝ=⟪w,M u⟫_ℝ:=by
    unfold M
    rw [london_tensor_pair_adjoint (fun s=>Option (I s)) s t hst]
    have H:(fun i j=>A j i)=A:=by funext i j;exact hSym j i
    rw [H,real_inner_comm]
  have hZ(b c d e:Bool)(h:(b=false∧d=false)∨(c=false∧e=false)):
      ⟪londonTensorSector I s t b c v,M (londonTensorSector I s t d e v)⟫_ℝ=0:=
    london_tensor_residual_sector_zero I s t hst A hS hT b c d e h v
  have hEq:⟪v,M v⟫_ℝ-2*⟪v00,M v11⟫_ℝ=
      ⟪v01,M v10⟫_ℝ+⟪v10,M v01⟫_ℝ+
      ⟪v01,M v11⟫_ℝ+⟪v11,M v01⟫_ℝ+
      ⟪v10,M v11⟫_ℝ+⟪v11,M v10⟫_ℝ+⟪v11,M v11⟫_ℝ:=by
    have H:v00+v01+v10+v11=v:=london_sector_partition I s t v
    conv_lhs => enter [1];rw [←H]
    simp only [map_add,inner_add_left,inner_add_right]
    unfold v00 v01 v10 v11
    rw [hZ false false false false (by decide),hZ false false false true (by decide),hZ false false true false (by decide),
      hZ false true false false (by decide),hZ false true false true (by decide),hZ true false false false (by decide),
      hZ true false true false (by decide),hSymM (londonTensorSector I s t true true v) (londonTensorSector I s t false false v)]
    ring
  have hSq(u w:LondonTensorH I)(hu:‖u‖^2≤Q)(hw:‖w‖^2≤Q):|⟪u,M w⟫_ℝ|≤C*Q:=by
    have hN:=actual_london_finite_tensor_pair_norm (fun s=>Option (I s)) s t hst A hC hNorm w
    have H:=abs_real_inner_le_norm u (M w)
    have H':‖u‖*‖w‖≤Q:=by nlinarith only [hu,hw,sq_nonneg (‖u‖-‖w‖)]
    exact H.trans ((mul_le_mul_of_nonneg_left hN (norm_nonneg u)).trans
      ((show ‖u‖*(C*‖w‖)=C*(‖u‖*‖w‖) by ring).le.trans (mul_le_mul_of_nonneg_left H' hC)))
  have h01:‖v01‖^2≤Q:=(pow_le_pow_left₀ (norm_nonneg _) (london_sector_norm_second I s t false v) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have h10:‖v10‖^2≤Q:=(pow_le_pow_left₀ (norm_nonneg _) (london_sector_norm_first I s t false v) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h11:‖v11‖^2≤Q:=(pow_le_pow_left₀ (norm_nonneg _) (london_sector_norm_first I s t true v) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  change |⟪v,M v⟫_ℝ-2*⟪v00,M v11⟫_ℝ|≤7*C*Q
  rw [hEq]
  have H1:=abs_le.mp (hSq v01 v10 h01 h10)
  have H2:=abs_le.mp (hSq v10 v01 h10 h01)
  have H3:=abs_le.mp (hSq v01 v11 h01 h11)
  have H4:=abs_le.mp (hSq v11 v01 h11 h01)
  have H5:=abs_le.mp (hSq v10 v11 h10 h11)
  have H6:=abs_le.mp (hSq v11 v10 h11 h10)
  have H7:=abs_le.mp (hSq v11 v11 h11 h11)
  apply abs_le.mpr
  constructor <;> linarith only [H1.1,H1.2,H2.1,H2.2,H3.1,H3.2,H4.1,H4.2,H5.1,H5.2,H6.1,H6.2,H7.1,H7.2]

#print axioms actual_london_tensor_residual_noncreation
end
end LondonLower
