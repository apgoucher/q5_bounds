import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRow
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeApply
import Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped

/-! # Transport of all typed rows

Read a preimage using the backward covering law. Its type supplies a
coordinate and its two rank bounds. The index swap stays below the same
coordinate by the table bound. Only the recursive component needs a
rank-transport premise.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open private align matched openRows release from Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRow
open private readType from Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped
open Order.Compose (hasType typed allTyped renIn renCoord renRow)
open GraphKit.Orders (dep_coord)
variable {p q w v a i τ j z t l r u : Fin n} {Q : HF.Formula n}

/-- Recursive rank transport only at a row's coordinate. -/
def KeepsLevel (Γ : List (HF.Formula n)) (F : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a z τ, Pf Δ (entry (f F) a z) 0 → Pf Δ (coordinateF τ) 48 →
      Pf Δ (inLevelF a τ) 96 → Pf Δ (inLevelF z τ) (28*Force.T)

theorem KeepsLevel.map (k : KeepsLevel Γ F) (e : Force.extend f Γ Δ) :
    KeepsLevel Δ (f F) := fun i => k (comp e i)

theorem hasDepth (v : Fin n) : depth (hasType v) ≤ 430 := by
  have c := dep_coord (3 : Fin (n+4))
  have l := dep_in 1 (3 : Fin (n+4))
  have r := dep_in 0 (3 : Fin (n+4))
  simp only [hasType,typed,depth_ex,depth_and,rowDepth,depth]
  omega

private theorem target (k : KeepsLevel Γ F) (s : Swaps Γ S)
    (src : Hit Γ (typed w τ i y a) 0)
    (row : Pf Γ (rowF v τ j y z) 0) (b : Pf Γ (swap S τ i j) 0)
    (edge : Pf Γ (entry F a z) 0) : Pf Γ (hasType v) (28*Force.T+144) := by
  have c := src.right.left.pf
  have ix := s.index (pad b (by decide)) (pad src.right.right.left.pf (by decide))
  have level := k (selfExtension Γ) a z τ edge c src.right.right.right.right.pf
  have fields := (done row).leftRight ((done c).leftRight ((done ix).leftRight
    ((done src.right.right.right.left.pf).leftRight (done level))))
  suffices h : Goal Γ (hasType v) (28*Force.T+144) from h (hasDepth v)
  unfold hasType
  apply Goal.witness τ
  rw [Line.rename_ex]
  apply Goal.witness j
  rw [Line.rename_ex,Line.rename_ex]
  apply Goal.witness y
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
  apply Goal.witness z
  simp only [typed,Line.rename_and,renRow,renIn,renCoord,rename]
  exact fields

private theorem renamedType (f : Fin n → Fin m) :
    rename f (typed w τ i y a) = typed (f w) (f τ) (f i) (f y) (f a) := by
  simp only [typed,Line.rename_and,renRow,renCoord,renIn,rename]

private theorem renamedHas (f : Fin n → Fin m) :
    rename f (hasType w) = hasType (f w) := by
  simp only [hasType,Line.rename_ex,renamedType]
  rfl

private theorem ofTyped (k : KeepsLevel Γ F) (s : Swaps Γ S)
    (src : Hit Γ (typed w τ i y a) 0)
    (mem : Pf Γ (.mem v p) 24) (r : Pf Γ (member .condition F S w v) 24) :
    Pf Γ (hasType v) (28*Force.T+600) := by
  have h := matched r src.left.pf
  refine pad (openRows (Q:=hasType v) h (by rw [rowMatchDepth]; decide)
    ((hasDepth ..).trans (by decide)) (e:=28*Force.T+164) ?_) (by decide)
  intro Δ c m
  have src' := src.map c
  rw [renamedType] at src'
  have a0 := align (s.eq.map c) src'.left.pf m
  rw [renamedHas]
  refine pad (release (p:=up6 p) (carry c mem) a0 ((hasDepth ..).trans (by decide))
    (d:=28*Force.T+144) ?_) (by decide)
  intro Ξ e _ row b edge
  have source := src'.map e
  rw [renamedType] at source
  exact target (k.map (comp c e)) (s.map (comp c e)) source row b edge

private theorem ofType (k : KeepsLevel Γ F) (s : Swaps Γ S)
    (src : Hit Γ (hasType w) 99) (mem : Pf Γ (.mem v p) 24)
    (r : Pf Γ (member .condition F S w v) 24) : Pf Γ (hasType v) (28*Force.T+891) := by
  apply readType (d:=28*Force.T+600) src (hasDepth v)
  intro m Δ f c τ i y a t
  rw [renamedHas]
  exact ofTyped (p:=f p) (k.map c) (s.map c) t (carry c mem) (carry c r)

theorem allTypes (k : KeepsLevel Γ F) (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (e : Pf Γ (entry F q p) 0) (src : Pf Γ (raw q) 72) :
    Goal Γ (allTyped p) (28*Force.T+1000) := by
  let P := HF.Formula.mem 0 p.succ
  have f := Order.added P Γ
  have u := (Hit.mk src ((depthRaw ..).trans (by decide))).shiftRaw f
  have m : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have cv := readCovers (s.eq.map f) (carryGraph f g)
      (x:=q.succ) (y:=p.succ) (pad (carry f e) (by decide))
  have y := backward (w:=0) cv (pad m (by decide))
  have h := Hit.mk y (by
    have c := depMember .condition F.succ.succ S.succ.succ 0 (Fin.succ (0 : Fin (n+1)))
    simp only [depth_ex,depth_and,depth]; omega)
  let A := andF (HF.Formula.mem 0 q.succ.succ) (member .condition F.succ.succ S.succ.succ 0 1)
  have l := Order.added A (P :: Γ.map (rename Fin.succ))
  have t := (u.shiftRaw l).typeAt (w:=0) h.opened.left.pf
  have i := comp f l
  have b := ofType (v:=1) (p:=p.succ.succ) (k.map i) (s.map i) t
    (pad (carry l m) (by decide)) h.opened.right.pf
  apply Goal.raise (d:=28*Force.T+945) _ (by decide)
  apply Goal.all
  apply Goal.imp
  refine h.elim (e:=28*Force.T+891) ?_
  rw [renamedHas]
  exact done b

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
