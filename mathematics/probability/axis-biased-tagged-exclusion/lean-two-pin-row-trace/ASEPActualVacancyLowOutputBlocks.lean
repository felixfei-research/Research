import ASEPActualCutoffScalarMinusStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualLowOutputBlock (n:ℕ) (r:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):Finset Site→ℂ:=
  if hn:0<n then actualPhysicalBallProjection n hn r g hg else g

theorem actualLowOutputBlockL2 (n:ℕ) (r:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualLowOutputBlock n r g hg B‖^2:=by
  unfold actualLowOutputBlock
  split_ifs with h
  · exact actualPhysicalBallL2 _ _ _ _ _
  · exact hg

inductive VacancyCenteredKind where | raise | number | lower

def actualVacancyCenteredSourceDegree (b:VacancyCenteredKind) (n:ℕ):ℕ:=
  match b with | .raise=>n-1 | .number=>n | .lower=>n+1

def actualVacancyCenteredBlock (b:VacancyCenteredKind) (a:Site) (V:ℕ→Finset Site→ℂ) (n:ℕ):Finset Site→ℂ:=
  match b with
  | .raise=>if n=0 then 0 else actualPinCreation a (V (n-1))
  | .number=>actualPinCreation a (pinSlice a (V n))
  | .lower=>pinSlice a (V (n+1))

theorem actualVacancyCenteredBlock_l2 (b:VacancyCenteredKind) (a:Site) (V:ℕ→Finset Site→ℂ) (hV:∀n,Summable fun B=>‖V n B‖^2) (n:ℕ):
    Summable fun B=>‖actualVacancyCenteredBlock b a V n B‖^2:=by
  cases b
  · unfold actualVacancyCenteredBlock
    split_ifs
    · simpa using (summable_zero:Summable (0:Finset Site→ℝ))
    · exact actualPinCreation_l2 _ _ (hV _)
  · exact actualPinCreation_l2 _ _ (pinSlice_l2 _ _ (hV _))
  · exact pinSlice_l2 _ _ (hV _)

def actualVacancyLowCenteredHigh (b:VacancyCenteredKind) (a:Site) (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (n:ℕ):Finset Site→ℂ:=
  actualLowOutputBlock n (r n) (actualVacancyCenteredBlock b a (actualHighTaggedOutput r j u hu) n)
    (actualVacancyCenteredBlock_l2 b a _ (actualHighTaggedOutput_l2 r j u hu) n)

theorem actualVacancyLowCenteredHigh_l2 (b:VacancyCenteredKind) (a:Site) (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (n:ℕ):
    Summable fun B=>‖actualVacancyLowCenteredHigh b a r j u hu n B‖^2:=
  actualLowOutputBlockL2 _ _ _ _

theorem actualVacancyLowCenteredHigh_mass (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (b:VacancyCenteredKind):
    (∑'n,homogeneousSqMass n (actualVacancyLowCenteredHigh b a r j u hu n))≠⊤:=by
  let f:=fun n=>homogeneousSqMass n (actualVacancyLowCenteredHigh b a r j u hu n)
  have h0:f 0≠⊤:=by
    have hg:=actualVacancyLowCenteredHigh_l2 b a r j u hu 0
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=∑' B,‖actualVacancyLowCenteredHigh b a r j u hu 0 B‖^2))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold f homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hh:=actualVacancyHighInputLowSummability γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail
  have hS:(∑'k,f (k+1))≠⊤:=by
    cases b
    · simpa [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,actualDegreeLowMass] using hh.1
    · simpa [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,actualDegreeLowMass] using hh.2.1
    · simpa [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,actualDegreeLowMass] using hh.2.2
  change (∑'n,f n)≠⊤
  let g:=fun n:ℕ=>if n=0 then 0 else f n
  have hs:Function.support g⊆{n:ℕ|0<n}:=by
    intro n hn
    by_contra he
    have h:n=0:=by simpa using he
    subst n;exact hn (by simp [g])
  have he:f=(fun n=>g n+(if n=0 then f 0 else 0)):=by
    funext n;by_cases hh:n=0 <;> simp [g,hh]
  have hdelta:(∑'n:ℕ,if n=0 then f 0 else 0)≠⊤:=by
    rw [tsum_eq_single 0]
    · simpa using h0
    · intro n hn;simp [hn]
  rw [he,ENNReal.tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨?_,hdelta⟩
  rw [←tsum_subtype_eq_of_support_subset hs]
  let e:ℕ≃{n:ℕ//0<n}:=⟨fun k=>⟨k+1,by omega⟩,fun k=>k.val-1,by intro k;simp,by intro k;apply Subtype.ext;change k.val-1+1=k.val;omega⟩
  change (∑'n:{n:ℕ//0<n},g n.val)≠⊤
  rw [←e.tsum_eq (fun n=>g n.val)]
  simpa [g,e] using hS

#print axioms actualVacancyLowCenteredHigh_mass
end
end ASEPTwoPin
