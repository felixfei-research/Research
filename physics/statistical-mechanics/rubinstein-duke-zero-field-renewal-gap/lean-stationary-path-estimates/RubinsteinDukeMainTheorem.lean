import RubinsteinDukeSimpleWalkCubicClosure
open Filter
open scoped Topology
namespace RubinsteinDuke

/-- Both asymptotics in the manuscript's principal theorem. The bond
count is L=n+1 and the repton count N=n+2. Renewal time is defined as
the inverse first strictly positive full signed eigenvalue. -/
theorem rd_zero_field_full_signed_main_theorem (d:ℝ)(hd:0<d):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))) ∧
      Tendsto (fun n:ℕ=>(1/gap n)/((n:ℝ)+2)^3) atTop (𝓝 (2*d/Real.pi^2)):=by
  obtain ⟨gap,hgap,hlim⟩:=rd_actual_full_signed_cubic_limit_unconditional d hd
  refine ⟨gap,hgap,hlim,?_⟩
  have HN:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have HI:Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0):=by
    simpa [one_div] using tendsto_inv_atTop_zero.comp HN
  have HL:Tendsto (fun n:ℕ=>rdLength n/((n:ℝ)+2)) atTop (𝓝 1):=by
    have H:Tendsto (fun n:ℕ=>1-1/((n:ℝ)+2)) atTop (𝓝 1):=by simpa using tendsto_const_nhds.sub HI
    apply H.congr
    intro n
    unfold rdLength
    have hn:((n:ℝ)+2)≠0:=by positivity
    field_simp
    ring
  have H:=((HL.pow 3).div hlim (by positivity : Real.pi^2/(2*d)≠0))
  convert H using 1
  · funext n
    have hg:(gap n)≠0:=(hgap n).1.ne'
    have hL:(rdLength n)≠0:=(rd_length_pos n).ne'
    have hN:((n:ℝ)+2)≠0:=by positivity
    change (1/gap n)/((n:ℝ)+2)^3=(rdLength n/((n:ℝ)+2))^3/(rdLength n^3*gap n)
    field_simp
  · field_simp

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_zero_field_full_signed_main_theorem
