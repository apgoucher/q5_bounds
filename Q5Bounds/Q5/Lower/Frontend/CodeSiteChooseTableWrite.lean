import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTable

/-! # Every comparison has a code in the separated table

The two arguments already lie in V_τ by stepF. Four intermediate
levels give rank room for encoding the triple (τ,(x,y)) in V_b. -/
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

open Rank

private theorem tripleAt (top : CheckRank.Frame Γ b V)
    (layers : Rank.Steps Γ τ s 4) (lt : Pf Γ (.mem s b) 24)
    (o : Hit Γ (ordered τ k w) 48) (i : Hit Γ (ordered x y k) 48)
    (l : Pf Γ (inLevelF x τ) 72) (r : Pf Γ (inLevelF y τ) 72) :
    Pf Γ (.mem w V) (2^120) := by
  cases layers with
  | next three edge₃ d₄ =>
    cases three with
    | next two edge₂ d₃ =>
      cases two with
      | next one edge₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          have l' := Order.Compose.mono d₁.ground d₁.ordinal d₁.existsLevel first l
          have r' := Order.Compose.mono d₁.ground d₁.ordinal d₁.existsLevel first r
          have right := pairRank d₁ d₂ d₃ edge₁ edge₂ i l' r'
          have left := d₃.contains (trans d₃.ordinal edge₂ (trans d₂.ordinal edge₁ first))
          have out := pairRank d₃ d₄ top.layer edge₃ lt o (pad (e:=2^100+1024+1400) left (by decide)) right
          exact pad (memOfIn top.layer.unif top.lev out) (by decide)

private theorem bound (top : CheckRank.Frame Γ b V) (lt : Pf Γ (.mem τ b) 0)
    (o : Pf Γ (ordered τ k w) 0) (i : Pf Γ (ordered x y k) 0)
    (l : Pf Γ (inLevelF x τ) 72) (r : Pf Γ (inLevelF y τ) 72) :
    Pf Γ (.mem w V) (2^120+48*4) := by
  apply top.room Rank.Steps.nil (pad lt (by decide)) w 4
  intro m Δ f j h s layers z
  have a : Hit Γ (ordered τ k w) 48 := ⟨pad o (by decide),of_decide_eq_true rfl⟩
  have e : Hit Γ (ordered x y k) 48 := ⟨pad i (by decide),of_decide_eq_true rfl⟩
  exact tripleAt h layers z (k:=f k) (a.map j) (e.map j)
    (carryIn j l) (carryIn j r)

private theorem putRecord (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (l : Pf Γ (inLevelF x τ) 72) (r : Pf Γ (inLevelF y τ) 72)
    (a : Pf Γ (relationF τ x y) 0) :
    Pf Γ (tripleF g τ x y) (2^121) := by
  let P := ordered x.succ y.succ 0
  let Q := ordered τ.succ.succ 1 0
  let i := added P Γ
  let j := added Q (P :: Γ.map (rename Fin.succ))
  let f := Force.comp i j
  have k : Hit Γ (ex P) 228 := ⟨Order.makePairs pair x y,of_decide_eq_true rfl⟩
  have q : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) 228 :=
    ⟨Order.makePairs (i _ pair) τ.succ 0,of_decide_eq_true rfl⟩
  have eq := carry f tab
  have r' := carry f a
  rw [specMap] at eq
  rw [renameRelation] at r'
  have inr : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (ordered x.succ.succ y.succ.succ 1) 0 := carry j k.opened.pf
  have left := carryIn f l
  have right := carryIn f r
  have w := bound (top.map f) (carry f lt) q.opened.pf inr left right
  have u := put eq w q.opened.pf inr r'
  refine pad (k.elim (p:=tripleF g τ x y) (e:=2^120+490) ?_
    (Order.Compose.small (dep_triple ..))) (by decide)
  refine q.elim (p:=rename Fin.succ (tripleF g τ x y)) (e:=2^120+442) ?_
  exact done u

theorem write (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (a : Pf Γ (relationF τ x y) 0) :
    Pf Γ (tripleF g τ x y) (2^121+48) := by
  have z : Hit Γ (ex (Order.witness τ x y)) 0 :=
    ⟨a,Order.Compose.small (dep_relation ..)⟩
  let f := added (Order.witness τ x y) Γ
  let i := z.opened.right
  have t := carry f tab
  have j := carry f a
  rw [specMap] at t
  rw [renameRelation] at j
  have u := putRecord (f _ pair) (top.map f) t (carry f lt)
    (pad i.left.pf (by decide)) i.right.left.pf j
  exact z.elim (p:=tripleF g τ x y) (e:=2^121) (done u) (Order.Compose.small (dep_triple ..))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
