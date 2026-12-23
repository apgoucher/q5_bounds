import Q5Bounds.Q5.Lower.Graph
import Q5Bounds.Q5.Lower.ReserveReflection

/-! # Returning a bounded witness through the graph

The caller moves by G. The evidence moves by G*G, which fixes a witness
below the declared guard D. There is no search for a graph preimage. -/

namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj env rename obj)
open MovePullFunding (Base)
open MoveLiveNest (guardAt IsSmallAt Strong)
open MoveLive MoveLive.Source

local notation "tab" => Q5Bounds.tables
private abbrev fresh {F : Ctx} : Raw (.raw::F) := .fvar .here

variable {F U : Ctx} {K : Book F} {Γ : Assumptions F} {c u : Raw F}
    {B : BinaryDesc F} {m V : Nat} {s t : Base m V} {E : Evidence m V}
    {σ : Tuple m F} {τ : Tuple m U} {y : Obj m} {v k : Cell}
    {J G J₀ : Nat} {ρ : Actual U F} {j : Fin (V+1)}

open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)
open MoveEntryPort (Rows)
open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands
open private Q5Bounds.Q5.Lower.sendWitness from Q5Bounds.Q5.Lower.ReserveReflection

variable {p w q r D : Position m}

theorem Window.covers (h : Window tables p w q r D J J₀) :
    D ≤ ScopeSupportFibres.move tables m J r := by
  exact FiniteTable.congruent_action_ge tables m (x := r.val)
    (FiniteTable.congruent_symm h.agrees) (congrArg Fin.val h.old).ge

theorem Installed.reflectBack {rest : List Cell}
    (h : Installed tables s j p w q r D J G J₀)
    (P : Form (.raw::U)) (wide : formulaRank P + 1 < j.val)
    (hc : valueTerm c = true) (owner : Within (s.coords 0) (raw σ c))
    (hit : guardAt V (raw σ c) = some r) (ok : ClearArgs ρ)
    (args : Follows (key D G) (arguments ρ σ) τ)
    (small : Within D y) (keep : Keeps tables E)
    (value : E s (read P (empty m) (cons y τ)) v)
    (caller : E s (.kont (read (bounded c (pullNext P ρ)) (empty m) σ)) k) :
    Checked tables (fun _ _ => False) E s (.declare send) (v::k::rest) := by
  obtain ⟨t,drop,both⟩ := h.relay.back.enter
  have left : Rows tables [G] s t (formulaRank P + 1) :=
    fun i hi => (both i (Nat.lt_of_le_of_lt hi wide)).1
  have right : Rows tables [(tab m).mul G G] s t (formulaRank P) :=
    fun i hi => (both i (Nat.lt_of_le_of_lt (Nat.le_succ_of_le hi) wide)).2
  have fixed : rename tab [(tab m).mul G G] y = y := small.fix ((tab m).mul G G) h.relay.back.fixes
  have young : Within (t.coords 0) y := by
    have fit : Within (t.coords 0) (rename tab [(tab m).mul G G] y) :=
      right.live (X := obj tab m) (x := y) (LaverWA0.MoveLive.valueHigher small h.live.le)
    rwa [fixed] at fit
  have bound : IsSmallAt V y (raw ((space m F).act [G] σ) c) := by
    refine .inr ⟨_,?_,LaverWA0.MoveLive.valueHigher small h.relay.jump⟩
    rw [raw_move,MoveLiveNest.guardAt_rename,hit]
    rfl
  have owns : Within (t.coords 0) (raw ((space m F).act [G] σ) c) := by
    rw [raw_move]
    exact left.live (X := obj tab m) (x := raw σ c) owner
  have align : Eq (α := (space m (.raw::U)).carrier)
      (@Space.act tab m (space m (.raw::U)) [(tab m).mul G G] (cons y τ))
      (cons y (arguments ρ ((space m F).act [G] σ))) := by
    refine (cons_map tab [(tab m).mul G G] y τ).trans ?_
    rw [fixed]
    exact congrArg (fun x : Tuple m U => @cons m _ Kind.raw y x)
      ((h.relay.back.matchTuple args).symm.trans (arguments_move ρ ok σ [G]).symm)
  have used := ((atForm m P).act [(tab m).mul G G] (cons y τ)).trans (congrArg (atForm m P).run align)
  have field := keep.move (fs := [(tab m).mul G G]) (t := t) value (by rw [read_rank]; exact right)
  change E t (((atForm m P).run (cons y τ)).map tab [(tab m).mul G G]) v at field
  rw [used] at field
  have evidence := keep.convert field (read_next P ρ ok ((space m F).act [G] σ) y).symm
  let U' := pullNext P ρ
  have rP : formulaRank U' = formulaRank P := by
    have eq := (read_next P ρ ok σ y).rank
    rwa [read_rank,read_rank] at eq
  have rank : formulaRank (bounded c U') = formulaRank P := by
    have eq := (read_abstract tab
      ((below (fresh (F := F)) (c.weakenFree Kind.raw)).conj U') (empty m) σ y).rank
    rw [read_rank,read_rank] at eq
    change max 0 (formulaRank ((below (fresh (F := F)) (c.weakenFree Kind.raw)).conj U').abstractFreeTop) = _
    rw [eq,formulaRank]
    change max 0 (max 0 (formulaRank U')) = _
    simp [rP]
  have moved := keep.move (t := t) (fs := [G]) caller (by
    rw [Ty.rank,read_rank]
    change Rows tab [G] s t (formulaRank (bounded c U') + 1)
    rw [rank]
    exact left)
  have eq := ((atForm m (bounded c U')).kont).act [G] σ
  change E t (((atForm m (bounded c U')).kont.run σ).map tab [G]) k at moved
  rw [eq] at moved
  exact Checked.advance drop (Q5Bounds.Q5.Lower.sendWitness (σ := (space m F).act [G] σ)
    hc bound owns young evidence moved)

end Q5Bounds.Q5.Lower
