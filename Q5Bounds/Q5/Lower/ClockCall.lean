import Q5Bounds.Q5.Lower.ClockRelay

namespace Q5Bounds.Q5.Lower.Clock
open LaverWA0 LaverWA0.MoveLive

open Q5Bounds.FiniteTable (BinaryFamily)
open MovePullFunding (Base)
open MoveEntryReserve (Image)
open MoveEntryOwner (Obj)

variable {m V : Nat} {A : BinaryFamily} {d : Nat} {s : Base m V} {S : Ty m}
    {v : Cell} {xs : List Cell} {op : Op}

theorem dispatch (real : v ≠ .arith) (callee : Timed A d s S v) (inputs : Supply (Timed A d) s S xs) :
    ∃ stamp body caps, ∃ t : Base m V, v = .fn stamp body caps ∧ t.budget < s.budget ∧
      Plan A (Timed A d) t := by
  cases callee with
  | @fn s u S body caps stamp j mode rank slot kept checked =>
    refine ⟨stamp,body,cells caps,u,rfl,slot.drop,?_⟩
    have args := Supply.enter (E := Timed A d) (A := A) (timedKeeps A d) inputs rank slot
    apply checked [] u (Image.id _) (Timed A d) (timedKeeps A d) _ xs
    · rw [Ty.map_nil]; exact args
    · intro z hz
      rw [Ty.map_nil]
      exact kept z hz
  | tick | refl | nestedTicket | ticket | classTicket | bound | fact | literal | pair | left | right | witness => cases inputs
  | arith => exact (real rfl).elim

/-- A true arithmetic procedure presented with actual operands has
a false operand. A continuation's polarity is the reverse of its input. -/
theorem argument (signed : Positive S) (inputs : Supply (Timed A d) s S xs) :
    ∃ v ∈ xs, ∃ T, Timed A d s T v ∧ Negative T := by
  cases inputs with
  | ret a => exact ⟨_,.head _,_,a,positive_kont.mp signed⟩
  | imp a k =>
    rcases positive_arr signed with no | yes
    · exact ⟨_,.head _,_,a,no⟩
    · exact ⟨_,.tail _ (.head _),_,k,negative_kont.mpr yes⟩
  | spec y _ k => exact ⟨_,.head _,_,k,negative_kont.mpr (positive_all signed y)⟩

theorem arithmeticCell (h : Timed A d s S .arith) : Positive S := by
  cases h with
  | arith a => exact a

private theorem enterBad {n body caps} (mode : Callable S)
    (h : Timed A d s S (.fn n body caps)) (bad : Negative S) :
    ∃ p xs, Probe (.fn n body caps) p xs ∧
      ∃ t : Base m V, t.budget < s.budget ∧ Plan A (Timed A d) t := by
  have actual {args} (supply : Supply (Timed A d) s S args) :
      ∃ t : Base m V, t.budget < s.budget ∧ Plan A (Timed A d) t := by
    obtain ⟨_,_,_,t,eq,drop,child⟩ := dispatch (v := .fn n body caps) (by intro eq; cases eq) h supply
    cases eq
    exact ⟨t,drop,child⟩
  cases S with
  | kont =>
    exact ⟨_,_,.one,actual (.ret (.arith (negative_kont.mp bad)))⟩
  | arr =>
    obtain ⟨yes,no⟩ := negative_arr bad
    exact ⟨_,_,.two,actual (.imp (.arith yes) (.arith (positive_kont.mpr no)))⟩
  | all =>
    obtain ⟨y,ok,no⟩ := negative_all bad
    exact ⟨_,_,.one,actual (.spec y (Live.any ok _) (.arith (positive_kont.mpr no)))⟩
  | _ => exact False.elim mode

/-- A false signed value has a path through its actual fields to an
executable callback. Data projections follow a finite value tree. At
the callback, the stored body starts strictly below the incoming budget. -/
theorem probe (h : Timed A d s S v) (bad : Negative S) :
    ∃ p xs, Probe v p xs ∧
      ∃ t : Base m V, t.budget < s.budget ∧ Plan A (Timed A d) t := by
  induction h with
  | fn mode rank slot kept checked =>
    exact enterBad mode (.fn mode rank slot kept checked) bad
  | arith yes => exact (disjoint yes bad).elim
  | refl h => exact (h.safe bad).elim
  | literal | nestedTicket | ticket => exact (negative_mem bad).elim
  | classTicket | tick => exact (negative_bel bad).elim
  | bound | fact => exact (negative_small bad).elim
  | pair _ _ ih jh =>
    rcases negative_pair bad with l | r
    · obtain ⟨p,xs,path,state⟩ := ih l
      exact ⟨p,xs,.fst path,state⟩
    · obtain ⟨p,xs,path,state⟩ := jh r
      exact ⟨p,xs,.snd path,state⟩
  | left _ ih =>
    obtain ⟨p,xs,path,state⟩ := ih (negative_either bad).1
    exact ⟨p,xs,.left path,state⟩
  | right _ ih =>
    obtain ⟨p,xs,path,state⟩ := ih (negative_either bad).2
    exact ⟨p,xs,.right path,state⟩
  | witness y _ _ ih =>
    obtain ⟨p,xs,path,state⟩ := ih (negative_someValue bad y)
    exact ⟨p,xs,.witness path,state⟩

end Q5Bounds.Q5.Lower.Clock
