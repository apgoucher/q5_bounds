import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceStep

/-! # The extended list of steps

A member i of v is an old index or equals y. The second case transports
the new step along i = y. Its three witnesses are the old terminal value,
the new terminal index, and the new terminal value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open SetArithmetic (two)

private theorem moveOne (a : Env Γ) (t : Pf Γ (one h y) 630)
    (e : Pf Γ (.eq i y) 0) : Pf Γ (one h i) 631 := by
  have d : Agree Γ (two h y) (two h i) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))
    · exact ⟨pad (a.refl h) (by decide),pad (a.refl h) (by decide)⟩
    · exact ⟨a.symm e,pad e (by decide)⟩
  have f := congrFull a (one (0 : Fin 2) 1) (by rw [oneDepth]; decide) _ _ d (by decide)
  rw [oneDepth] at f
  have k : Pf Γ (.imp (one h y) (one h i)) 573 := f
  exact ap k t

private theorem Keep.each (k : Keep Γ g h y v)
    (s : Pf Γ (successor y v) 256) (old : Pf Γ (steps g y) 120)
    (last : Pf Γ (one h y) 630) (m : Pf Γ (.mem i v) 0) : Pf Γ (one h i) 798 := by
  have split := ap (successorTest s i).1 m
  let p := HF.Formula.mem i y
  let q := HF.Formula.eq i y
  have bound : price (steps g y) ≤ K := by rw [price,stepsDepth]; decide
  have f : Pf Γ (.imp p (one g i)) 122 := (old.allE i).enlarge (max_le le_rfl bound) le_rfl
  have x : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have l := (k.push p).old x (pad (ap (extra _ f) x) (by decide))
  have r := moveOne (k.env.push q) (i:=i) (extra q last) (get List.mem_cons_self)
  exact choose split l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [oneDepth]; decide)

theorem Keep.extend (k : Keep Γ g h y v) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (old : Pf Γ (steps g y) 120)
    (l : Pf Γ (entry g y c) 128) (r : Pf Γ (entry h v w) 522) :
    Pf Γ (steps h v) 804 := by
  have last := oneStep (k.copy (pad k.notSelf (by decide)) l) s t r
  let m := HF.Formula.mem 0 v.succ
  have f := (k.next m).each (i:=0) (AddSeed.raise m s) (AddSeed.raise m old)
    (AddSeed.raise m last) (get List.mem_cons_self)
  apply f.impI.allI.enlarge _ le_rfl
  simp only [price,depth,oneDepth,K,cap]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.AddAdvance
end
