import Q5Bounds.Q5.Lower.ClockTester
import Q5Bounds.Tables.Canonical

/-! # Supplying hereditary evidence for a numerical input

The caller gives the integer at run time. At that numeral, the program
can answer an arbitrary class supplied by a later caller. -/

namespace Q5Bounds.Q5.Lower.GuardedNumeral

open LaverWA0 MoveLive Clock
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Obj Tuple Value Within env rename)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

open private Q5Bounds.Q5.Lower.Clock.antecedent
  Q5Bounds.Q5.Lower.Clock.consequence
  Q5Bounds.Q5.Lower.Clock.guarded
  from Q5Bounds.Q5.Lower.ClockTester

local notation "tab" => Q5Bounds.tables

variable {m V n i j R L : Nat} {s t : Base m V}
    {E : Evidence m V} {S : Ty m} {v k : Cell}
    {C : Value m .cls}

/-- Save a concrete list of captures. The body runs at any later image
of the saved frame. The caller continues immediately with the closure. -/
theorem install {caps : Caps m} {xs : List Cell} {ids : List Nat} {p q : Op}
    (fund : Reserve tab (cutCost L R) s)
    (wide : S.rank ≤ V) (mode : Callable S) (keep : Keeps tab E)
    (fetchCaps : fetch xs ids = some (cells caps))
    (capture : ∀ z ∈ caps, E s z.1 z.2)
    (body : ∀ fs (w : Base m V) (G : Evidence m V), Reserve tab R w → Keeps tab G →
      Rows tab fs s w V → (∀ z ∈ caps, G w (z.1.map tab fs) z.2) →
      ∀ args, Supply G w (S.map tab fs) args → Checked tab Only G w p (args ++ cells caps))
    (tail : ∀ (a : Nat) (w : Base m V) (G : Evidence m V), Reserve tab L w →
      Rows tab [a] s w V → (s.coords (high V)).val ≤ FiniteTable.signature m a →
      Keeps tab G → (∀ u U a, E u U a → G u U a) →
      ∀ v, G w S v → Checked tab Only G w q (v :: xs)) :
    Checked tab Only E s (.alloc p ids q) xs := by
  let j : Fin (V+1) := ⟨S.rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,a,push,run,held⟩ := fund.save j
  have low : (s.coords (high V)).val ≤ FiniteTable.signature m a := by
    rw [push.critical]
    apply s.ordered.monotone
    exact (Nat.min_le_left 1 V).trans (callable_pos mode)
  refine Checked.alloc (S := S) (caps := caps) (j := j) MoveEntryReserve.idle push.leftDrop
    (fs := [a]) (fun k _ => push.leftRows k) mode rfl ⟨push.edge,push.low⟩ push.saved
    fetchCaps ?_ ?_ ?_
  · intro z hz
    have cap := keep.move (t := u) (fs := []) (capture z hz) (fun k _ => push.rightRows k)
    rwa [Ty.map_nil] at cap
  · intro fs w image _ G stable
    exact body fs w G (held.keep image) stable (fun k _ => by rw [image.row,push.rightRows])
  · intro G stable old ref
    exact tail a t G run (fun k _ => push.leftRows k) low stable old _ ref

theorem carried {fs : List Nat}
    (keep : Keeps tab E) (e : E s S v) (h : Rows tab fs s t V) :
    E t (S.map tab fs) v := keep.move e (fun j _ => h j (Nat.le_of_lt_succ j.isLt))

private abbrev param (n : Nat) (C : Value m .cls) : Tuple m [.cls,.num] := cons C (atNum m n)
private abbrev progressTy (n : Nat) (C : Value m .cls) : Ty m :=
  .all .raw Q5Bounds.Q5.Lower.Clock.consequence (param n C) (empty m)
private abbrev prior (n i : Nat) (C : Value m .cls) : Ty m :=
  .all .raw Q5Bounds.Q5.Lower.Clock.antecedent (cons (num m i) (param n C)) (empty m)
private abbrev output (i : Nat) (C : Value m .cls) : Ty m := .bel (num m i) C
private abbrev arrow (n i : Nat) (C : Value m .cls) : Ty m :=
  .arr (prior n i C) (output i C)
private abbrev target (n : Nat) (C : Value m .cls) : Ty m :=
  .arr (progressTy n C) (output n C)

private theorem paramMap (fs : List Nat) :
    Eq (α := Tuple m [.cls,.num]) ((env tab m _).act fs (param n C))
      (param n (rename tab fs C)) := by
  unfold param
  rw [cons_map, numMap]

private theorem progressMap (fs : List Nat) :
    (progressTy n C).map tab fs = progressTy n (rename tab fs C) := by
  unfold progressTy
  rw [Ty.map, paramMap, nilMap]

private theorem priorMap (fs : List Nat) :
    (prior n i C).map tab fs = prior n i (rename tab fs C) := by
  unfold prior
  rw [Ty.map, cons_map, paramMap, nilMap]
  rfl

private theorem outputMap (fs : List Nat) :
    (output i C).map tab fs = output i (rename tab fs C) := rfl

private theorem targetMap (fs : List Nat) :
    (target n C).map tab fs = target n (rename tab fs C) := by
  unfold target
  rw [Ty.map, progressMap, outputMap]

private theorem guardedRead :
    read Q5Bounds.Q5.Lower.Clock.guarded (param n C) (empty m) = target n C := by
  rw [Q5Bounds.Q5.Lower.Clock.guarded, MoveLive.read, MoveLive.read, MoveLive.read]
  rw [slot_eval _ _ _ (by rfl),slot_eval _ _ _ (by rfl)]
  rfl

private def usePrior : Op := .alloc (.call 0 [1,2]) [0,2] (.call 2 [0])

private theorem usePrior_ok {u : Cell} (wide : 12 ≤ V) (money : Reserve tab 3 s)
    (keep : Keeps tab E) (live : Live s C)
    (pre : E s (prior n i C) u) (prog : E s (progressTy n C) v)
    (caller : E s (.kont (output i C)) k) :
    Checked tab Only E s usePrior [u,v,k] := by
  refine install (S := .kont (arrow n i C))
    (caps := [(prior n i C,u),(.kont (output i C),k)]) (L := 0) (R := 0)
    money (le_trans (by decide : 7 ≤ 12) wide) trivial keep rfl ?_ ?_ ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact pre
    · exact caller
  · intro fs w G _ _ _ caps args input
    have arg := caps _ (List.mem_cons_self ..)
    have ret := caps _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    unfold arrow at input
    rw [Ty.map,Ty.map] at input
    cases input with
    | ret step => exact Checked.call rfl rfl step (.imp arg ret)
  · intro a w G _ rows low _ old _ cont
    have next := carried keep prog rows
    rw [progressMap,live.fix a low] at next
    exact .call rfl rfl (old _ _ _ next)
      (.spec (num m i) (by intro p h; cases h) cont)

private def recur (p : Op) : Op :=
  .alloc (.alloc (.shuffle [] 0 (.shuffle [2,1] 3 p)) [1] (.call 1 [0])) [0] usePrior

private def Handles (V R j : Nat) (p : Op) : Prop :=
  ∀ {m : Nat} {s : Base m V} {E : Evidence m V} {n i : Nat}
      {C : Value m .cls} {v k : Cell}, i < j → 12 ≤ V → Reserve tab R s →
      Keeps tab E → Live s C → E s (progressTy n C) v → E s (.kont (output i C)) k →
      Checked tab Only E s p [v,k]

private theorem prior_ok {p : Op} (ih : Handles V R j p)
    (hi : i ≤ j) (wide : 12 ≤ V) (money : Reserve tab (R+3) s)
    (keep : Keeps tab E) (live : Live s C) (prog : E s (progressTy n C) v)
    {args} (input : Supply E s (prior n i C) args) :
    Checked tab Only E s (.alloc (.shuffle [] 0 (.shuffle [2,1] 3 p)) [1] (.call 1 [0]))
      (args ++ [v]) := by
  obtain ⟨x,k,rfl,lx,caller⟩ := input.universal
  change E s (.kont (.arr (.mem x (num m i)) (.bel x C))) k at caller
  refine install (S := .arr (.mem x (num m i)) (.bel x C))
    (caps := [(progressTy n C,v)]) (L := 0) (R := R)
    (money.shorten (by unfold cutCost; omega))
    (le_trans (by decide : 3 ≤ 12) wide) trivial keep rfl ?_ ?_ ?_
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact prog
  · intro fs w G fund stable rows caps args supplied
    have step : G w ((progressTy n C).map tab fs) v := caps _ (List.mem_singleton_self _)
    rw [progressMap] at step
    have here := live.move rows (show 1 ≤ V by omega)
    rw [Ty.map,Ty.map,Ty.map] at supplied
    cases supplied with
    | imp mem ret =>
      refine Checked.memberOfNumeral (k := 0) rfl mem ?_
      intro b eq lt
      rw [eq] at ret
      exact Checked.shuffle rfl (ih (lt_of_lt_of_le lt hi) wide fund stable here step ret)
  · intro a w G _ rows low _ old _ cont
    have next := carried keep caller rows
    rw [Ty.map,Ty.map,Ty.map,Ty.map,lx.fix a low,live.fix a low] at next
    exact .call rfl rfl (old _ _ _ next) (.ret cont)

private theorem recur_ok {p : Op} (ih : Handles V R j p) :
    Handles V (R+6) (j+1) (recur p) := by
  intro m s E n i C v k hi wide money keep live prog caller
  refine install (S := prior n i C) (caps := [(progressTy n C,v)]) (L := 3) (R := R+3)
    (money.shorten (by unfold cutCost; omega))
    (le_trans (by decide : 5 ≤ 12) wide) trivial keep rfl ?_ ?_ ?_
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact prog
  · intro fs w G fund stable rows caps args supplied
    have step : G w ((progressTy n C).map tab fs) v := caps _ (List.mem_singleton_self _)
    rw [progressMap] at step
    rw [priorMap] at supplied
    exact prior_ok ih (Nat.le_of_lt_succ hi) wide fund stable
      (live.move rows (show 1 ≤ V by omega)) step supplied
  · intro a w G fund rows low stable old _ pre
    have now := carried keep prog rows
    have later := carried keep caller rows
    rw [progressMap,live.fix a low] at now
    rw [Ty.map,outputMap,live.fix a low] at later
    have here := live.move rows (show 1 ≤ V by omega)
    rw [live.fix a low] at here
    exact usePrior_ok wide fund stable here pre (old _ _ _ now) (old _ _ _ later)

/-- The recursive branch is used only after checking a literal member
of the current numeral. The last, unreachable branch has no predecessor. -/
private def descend : Nat → Op
  | 0 => .call 0 []
  | j+1 => recur (descend j)

private theorem descend_ok (V j : Nat) : Handles V (6*j) j (descend j) := by
  induction j with
  | zero => intro _ _ _ _ i _ _ _ h; exact False.elim (Nat.not_lt_zero i h)
  | succ j ih =>
    rw [Nat.mul_succ,descend]
    exact recur_ok ih

def hereditary (n : Nat) : Op := .alloc (descend (n+1)) [] (.call 1 [0])

theorem hereditary_ok (wide : 12 ≤ V) (money : Reserve tab (6*n+9) s)
    (keep : Keeps tab E) {args} (input : Supply E s (rawType m n) args) :
    Checked tab Only E s (hereditary n) args := by
  change Supply E s (.all .cls Q5Bounds.Q5.Lower.Clock.guarded (atNum m n) (empty m)) args at input
  obtain ⟨C,k,rfl,live,caller⟩ := input.universal
  rw [guardedRead] at caller
  refine install (S := target n C) (caps := []) (L := 0) (R := 6*(n+1))
    (money.shorten (by unfold cutCost; omega))
    (le_trans (by decide : 9 ≤ 12) wide) trivial keep rfl (by simp) ?_ ?_
  · intro fs w G fund stable rows _ args supplied
    rw [targetMap] at supplied
    cases supplied with
    | imp prog ret =>
      exact descend_ok V (n+1) (Nat.lt_succ_self n) wide fund stable
        (live.move rows (show 1 ≤ V by omega)) prog ret
  · intro a w G _ rows low _ old _ cont
    have next := carried keep caller rows
    rw [Ty.map,targetMap,live.fix a low] at next
    exact .call rfl rfl (old _ _ _ next) (.ret cont)

end Q5Bounds.Q5.Lower.GuardedNumeral
