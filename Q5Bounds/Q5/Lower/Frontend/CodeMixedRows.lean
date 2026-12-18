import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRow
import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseLayer

import Q5Bounds.Q5.Lower.Frontend.CodeMixedMoves
import Q5Bounds.Q5.Lower.Frontend.CodeMixedLow
import Q5Bounds.Q5.Lower.Frontend.CodeMixedHigh

/-! # The common-index lemma at a matched pair of rows. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Order.Compose (raw depthRaw)
open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)

theorem crossed (k : Cut Γ p c L r) (ext : Ext Γ) (fix : Pf Γ (fixes F L) (2^224))
    (fn : Pf Γ (functional F) 0) (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (rq : Hit Γ (raw q) 72) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (act : Pf Γ (used p t τ i) 0)
    (wm : Pf Γ (.mem w q) 24) (row : Pf Γ (rowF w τ i y a) 24)
    (vm : Pf Γ (.mem v p) 0) (src : Pf Γ (rowF v τ j y u) 0)
    (sw : Pf Γ (swap S τ i j) 0) (pair : Pf Γ (entry F a u) 0) :
    Pf Γ (.mem w r) (2^229) := by
  let A := HF.Formula.mem τ c
  let B := Force.N A
  have l := plusHyp Γ A
  have lo := low (k.map l) (ext.map l) (extra A fix) (extra A fn) (extra A table) (rq.shiftRaw l)
    (get (u:=A) List.mem_cons_self) (extra A wm) (extra A row) (extra A vm)
    (extra A src) (extra A sw) (extra A pair)
  have vi := atIndex rq co (has wm row)
  have u' := has (pad vm (by decide)) (pad src (by decide))
  have j' := seen (p:=p) (t:=t) (τ:=τ) (i:=j) (y:=y) (x:=u)
    (Switch.left u' (by simp only [Switch.orDepth,Table.depHas]; decide))
  have m := move (plusHyp Γ B) τ i (extra B lt) (get (u:=B) List.mem_cons_self)
    (extra B co) (extra B vi) (extra B act)
  have bad := displaced (k.low.ground.equality.push B) (.tail _ irr) (extra B table)
    (extra B act) (pad (extra B j') (by decide)) m (extra B sw)
  have hi := Switch.fromFalse (A:=HF.Formula.mem w r) bad (of_decide_eq_true rfl)
  exact pad (Order.Compose.Joint.byStage (t:=τ) (a:=c) (P:=.mem w r)
    (of_decide_eq_true rfl) lo hi) (by decide)

private theorem matching (k : Cut Γ p c L r) (ext : Ext Γ)
    (fix : Pf Γ (fixes F L) (2^224)) (fn : Pf Γ (functional F) 0)
    (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (h : Pf Γ (graph .condition F M S) 0) (back : Pf Γ (entry F q p) 512)
    (rq : Hit Γ (raw q) 72) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (act : Pf Γ (used p t τ i) 0)
    (wm : Pf Γ (.mem w q) 24) (row : Pf Γ (rowF w τ i y a) 24) :
    Pf Γ (.mem w r) (2^229+1000) := by
  refine Carrier.byRow (Q:=.mem w r) (d:=2^229) k.low.ground.equality h back wm row
    (of_decide_eq_true rfl) ?_
  intro m Δ f j v i' a' vm src sw pair
  have u := carry j act
  have c' := carry j co
  have t' := carry j table
  rw [renUsed] at u
  rw [renCoord] at c'
  rw [Table.renDefines] at t'
  exact crossed (F:=f F) (a:=f a) (w:=f w) (k.map j) (ext.map j)
    (carry j fix) (carry j fn) t' (j _ irr) (move.map j)
    (rq.shiftRaw j) (carry j lt) c' u (carry j wm) (carry j row)
    vm src sw pair

theorem stays (k : Cut Γ p c L r) (ext : Ext Γ)
    (fix : Pf Γ (fixes F L) (2^224)) (fn : Pf Γ (functional F) 0)
    (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (h : Pf Γ (graph .condition F M S) 0) (rev : Pf Γ (Reverse.symmetric F) 0)
    (fromP : Pf Γ (entry F p q) 0) (rq : Pf Γ (raw q) 256) :
    Stays Γ b p t q r := by
  have u : Pf Γ (Reverse.reverseAt F p) 2 :=
    (rev.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  have back : Pf Γ (entry F q p) 512 := pad (Reverse.reverseUse u fromP) (by decide)
  intro m Δ f j τ i w y a lt co act wm row
  let A := raw (f q)
  have t := plusHyp Δ A
  have l := comp j t
  have r0 := (Hit.mk rq ((depthRaw q).trans (by decide))).shiftRaw j
  have t' := carry l table
  rw [Table.renDefines] at t'
  have raw' : Hit (A :: Δ) (raw (f q)) 72 :=
    ⟨get List.mem_cons_self, (depthRaw ..).trans (by decide)⟩
  have m := matching (F:=f F) (k.map l) (ext.map l) (carry l fix) (carry l fn)
    t' (l _ irr) (move.map l) (carryGraph l h) (carry l back) raw'
    (extra A lt) (extra A co) (extra A act) (extra A wm) (extra A row)
  exact pad (cite (Q:=.mem w (f r)) r0.pf (r0.size.trans (by decide)) (of_decide_eq_true rfl) m)
    (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
