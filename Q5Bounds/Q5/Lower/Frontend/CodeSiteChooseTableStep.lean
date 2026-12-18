import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableWrite
import Q5Bounds.Q5.Lower.Frontend.CodeMixedHistory

/-! # The comparison table has the next row once the previous rows hold

Forwards, a selected entry is backed by a history witness. Change that
witness to our table at the (possibly singular) ordinal τ. Backwards,
the previous rows are themselves the history required for the entry. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

open Greatest.Permutation.Mixed (carryLaw)
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

private theorem useOther (a : Order.closed n Order.Change.law ∈ Γ)
    (ord : Pf Γ (ordinalFormula τ) 512) (hist : Pf Γ (Order.history g τ) 512)
    (other : Hit Γ (Order.record h τ x y) 0) :
    Pf Γ (stepF g τ x y) (2^225+4) := by
  let Ω := [closedAtInput Order.Change.law]
  have i : Order.Inputs Ω Γ τ := by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    rw [closedAtInput,Line.rename_comp,
      show (fun _ : Fin 1 => τ) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
        from funext (fun t => t.elim0)]
    exact a
  let σ : Fin 6 → Fin n := Fin.cases τ (Fin.cases g (Fin.cases h
    (Fin.cases x (Fin.cases y (fun _ => τ)))))
  have ij : closedAtInput Order.Change.law ∈ Ω := List.mem_cons_self
  have u := carry (i.fill σ rfl) (Order.Change.changeOrdinal ij)
  simp only [rename,renOrd,renameHistory,renameStep] at u
  exact ap (ap (ap (ap u ord) hist) other.left.pf) other.right.pf

theorem atOrdinal (a : Order.closed n Order.Change.law ∈ Γ)
    (ord : Pf Γ (ordinalFormula τ) 512) (hist : Pf Γ (Order.history g τ) 512)
    (r : Pf Γ (relationF τ x y) 7300) :
    Pf Γ (stepF g τ x y) (2^225+52) := by
  let i := added (Order.witness τ x y) Γ
  have t := carry i ord
  have h := carry i hist
  rw [renOrd] at t
  rw [renameHistory] at h
  have w : Hit Γ (ex (Order.witness τ x y)) 7300 :=
    ⟨r, Order.Compose.small (dep_relation ..)⟩
  refine w.elim (p:=stepF g τ x y) (e:=2^225+4) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done (useOther (h:=0) (carryLaw i a) t h w.opened)

private theorem returnEntry (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (hist : Pf Γ (Order.history g τ) 512) (s : Pf Γ (stepF g τ x y) 0) :
    Pf Γ (tripleF g τ x y) (2^122) := by
  let P := relationF τ x y
  let i := Joint.push Γ P
  have t := write (x:=x) (y:=y) (.tail _ pair) (top.map i)
    (Order.extra P tab) (Order.extra P lt) (get List.mem_cons_self)
  have z := Order.introduce (hist.andI s (Order.recordFits g τ x y))
  exact pad (t.inlineProof z) (by decide)

private theorem cell (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Order.closed n Order.Change.law ∈ Γ)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (hist : Pf Γ (Order.history g τ) 512) (x y : Fin n) :
    Goal Γ (equation g τ x y) (2^225+78) := by
  let P := tripleF g τ x y
  let Q := stepF g τ x y
  have o := ordinalDown (ordOfReg top.reg) lt
  have r := read (s:=τ) (u:=x) (v:=y) (top.ground.equality.push P)
    (Order.extra P tab) (get List.mem_cons_self)
  have u := atOrdinal (.tail _ a) (pad (Order.extra P o) (by decide))
    (Order.extra P hist) r
  have v := returnEntry (x:=x) (y:=y) (.tail _ pair) (top.map (Joint.push Γ Q))
    (Order.extra Q tab) (Order.extra Q lt) (Order.extra Q hist) (get List.mem_cons_self)
  exact (done u).imp.leftRight (done v).imp

theorem stage (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Order.closed n Order.Change.law ∈ Γ)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (hist : Pf Γ (Order.history g τ) 512) :
    Goal Γ (rows g τ) (2^225+86) := by
  have j := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  have q := carry j tab
  have z := carry j hist
  rw [specMap] at q
  rw [renameHistory] at z
  exact (cell (j _ pair) (top.map j) (carryLaw j a) q (carry j lt) z 1 0).all.all

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
