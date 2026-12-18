import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilter

/-! # Supply the Union filter once and insert a row into it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done sub iffF)
open Force (Pf K Site named valid get ap pad carry comp)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {r u z c s v A Z : Fin n} {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

theorem Rows.put (h : Rows Γ w u A Z) (l : Pf Γ (.mem r A) e)
    (o : Pf Γ (op z c r) d) (jc : Pf Γ (doubleton s s c) d)
    (sv : Pf Γ (Force.valid w s) d) (nz : Pf Γ (named w z) d)
    (v₁ : Pf Γ (Atoms.EqLogic.active w s v u) d)
    (v₂ : Pf Γ (Atoms.EqLogic.active w s z v) d) :
    Pf Γ (.mem r Z) (max d e+512) := by
  have b : Goal Γ (parts w u r z c s v) (d+72) := by
    unfold parts
    exact (((done o).leftRight (done jc)).leftRight
      (((done sv).leftRight (done nz)).leftRight ((done v₁).leftRight (done v₂)))).raise
        (by omega)
  have a : Goal Γ (test w u r) (d+120) := by
    unfold test
    refine Goal.witness (d:=d+108) z ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+96) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+84) s ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+72) v ?_
    simp only [renameParts]
    exact b
  have p := (h.atRow r).right
  exact pad (ap p.pf (((done l).leftRight a) p.assume.size)) (by omega)

private theorem separate (ready : GroundRules.Ready Γ rules) (w : Site n) (u A : Fin n) :
    Pf Γ (ex (describe (w.map Fin.succ) u.succ A.succ 0)) 10 := by
  have i : GroundRules.Rule.separate (n:=4) filterTest (by decide)
      ((testSize ..).trans (by decide)) ∈ rules := List.mem_cons_self
  have h := ready.separate i A (Fin.cases u (three w.carrier w.order w.names))
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filterTest,renameTest] at h
  exact h

theorem withRows (ready : GroundRules.Ready Γ rules) (w : Site n) (u A : Fin n)
    (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Z, Rows Δ (w.map f) (f u) (f A) Z → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+160) := by
  let P := describe (w.map Fin.succ) u.succ A.succ 0
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 190 := describeSize ..
    rw [depth_ex]; omega
  have h := body (Order.added P Γ) 0 ⟨get List.mem_cons_self⟩
  exact pad ((separate ready w u A).exE h (Order.room sz) size) (by omega)

open Prepared.Bearing.HeadSite (expanded)
open Order.Compose.Joint.Ordinals (headClosed)

theorem readyAt {α : Fin 19 → Fin n} (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) : GroundRules.Ready Γ rules := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  exact fun r i => c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ (paid _ i))))))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
