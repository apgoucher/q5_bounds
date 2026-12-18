import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSlots

/-! # Reporting a requested row missing from a closed substitution table

The term and formula cases differ only at the final choice of column.
All witnesses live below the same limit supplied by the test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}
open private Probe.localInstance from Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport
open private Logic.replayHeader from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
open Trail.Loaded (loaded)
variable {k : Nat}

private theorem testShape :
    Inst.bad = P.ex 9 (.ex 10 (.both Logic.header (probes Inst.probe))) := rfl

private theorem probe {ρ : Fin 20 → Fin n} (hk : k ≤ 1)
    (kind : Fits Γ (queryStage.view ρ (.eq (.var 22) (.lit k))) (2^230))
    (ask : Fits Γ (queryStage.view ρ Inst.ask) (2^231))
    (missing : Fits Γ (queryStage.view ρ (Inst.missing k)) (2^232+2^226)) :
    Fits Γ (queryStage.view ρ Inst.probe) (2^232+2^226+64) := by
  have z := Stage.both kind missing
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact (Stage.both ask (Stage.left
      (.both (.eq (.var 22) (.lit 1)) (Inst.missing 1)) z)).pad (by decide)
  · exact (Stage.both ask (Stage.right
      (.both (.eq (.var 22) (.lit 0)) (Inst.missing 0)) z)).pad (by decide)

theorem report (A : Base Γ)
    (r : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (line : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (h : Parts Γ c (f 10) (f 6)) (room : Room Γ L t o x y a b z w)
    (hk : k ≤ 1) (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o k) 24)
    (ask : Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w) Inst.ask) (2^231))
    (missing : Fits Γ (queryStage.view
      (querySlots f L Z l D M c t o x y a b z w) (Inst.missing k)) (2^232+2^226)) :
    Pf Γ (bad Inst.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232+2^226+2048) := by
  let ρ := querySlots f L Z l D M c t o x y a b z w
  let σ := pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have sy := h.below A r.nl (AddSeed.pad line.head (by decide)) r.head
  have left := smallOf A r.nl h.left sy.1 (by decide)
  have right := smallOf A r.nl h.right sy.2 (by decide)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have p := probe (ρ:=ρ) hk (kindAt A hk no lit) ask missing
  have q := roomAt (p:=Inst.probe) (Logic.limit f L Z l D M c) room p
  have header := Logic.replayHeader (Z:=Z) (l:=l) (L:=L) (D:=D) (M:=M) A line.head h
  have u := Stage.pick (j:=10) (p:=.both Logic.header (probes Inst.probe)) (lim.push c 9)
    right (Stage.both header q)
  have out := Stage.pick (j:=9) (p:=.ex 10 (.both Logic.header (probes Inst.probe))) lim left u
  have k : Fits Γ (bad Inst.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232+2^226+2048) := by
    rw [testShape]
    exact out.pad (by decide)
  apply k
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have s := Probe.localInstance
  unfold Trail.Local at s
  exact (ready.bound σ Inst.bad).trans (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
