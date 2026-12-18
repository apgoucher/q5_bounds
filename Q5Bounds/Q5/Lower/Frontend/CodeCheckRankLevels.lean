import Q5Bounds.Q5.Lower.Frontend.CodeRowRankSteps
import Q5Bounds.Q5.Lower.Frontend.CodeRowRankPair
import Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

/-! # Three intermediate levels below the regular stage

Use the actual level L at κ to obtain a bound b in κ for the members
of y in L. The limit clause of regularity gives b ∈ r ∈ s ∈ h ∈ κ.
Each intermediate level exists by restricting the given computation,
and its index is an ordinal by downward closure. The bound b places
both y and an empty set in the level at r. Pairing raises the bound
twice, so the tag belongs to the level at h. The old members of y
are there as well. Thus h bounds every member after adjoining the tag.

The argument uses neither a name domain nor a condition. The level
witness is a separate hypothesis from regularity. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckRank
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf K N ap get pad carry comp)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b r s h t x y z u v : Fin n}

structure Frame (Γ : List (HF.Formula n)) (κ L : Fin n) : Prop where
  ground : Ground Γ
  reg : Pf Γ (regularF κ) 24
  lev : Pf Γ (level κ L) 24

theorem Frame.map (a : Frame Γ κ L) (i : Force.extend f Γ Δ) :
    Frame Δ (f κ) (f L) := by
  have r := carry i a.reg
  have l := carry i a.lev
  rw [renReg] at r
  rw [renLevel] at l
  exact ⟨a.ground.map i,r,l⟩

theorem Frame.below (a : Frame Γ κ L) (i : Pf Γ (.mem b κ) 24) : Rank.Layer Γ b := by
  have o := ordinalDown (ordOfReg a.reg) i
  have l := levelBelow a.lev i
  have s := levelDepth b.succ 0
  exact ⟨a.ground,pad o (by decide),pad l (by decide),by rw [depth_ex]; omega⟩

theorem Frame.limit (a : Frame Γ κ L) (i : Pf Γ (.mem b κ) 24) :
    Hit Γ (ex (andF (.mem b.succ 0) (.mem 0 κ.succ))) 99 := by
  have r := Hit.mk a.reg (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (.all (.imp (.mem 0 κ.succ)
      (ex (andF (.mem 1 0) (.mem 0 κ.succ.succ))))) 96 := r.right.right.left
  exact (p.atSlot b).ap i

theorem Frame.values (a : Frame Γ κ L) : Hit Γ (levelLaw κ L) (2^100+6) :=
  (a.ground.uniformAt (ordOfReg a.reg)).values a.lev

theorem Frame.bound (a : Frame Γ κ L) (i : Pf Γ (.mem y L) 24) :
    Hit Γ (lowerBound y κ) (2^100+57) :=
  (a.values.character y).left.ap i

theorem Frame.into (a : Frame Γ κ L) (i : Pf Γ (.mem b κ) 24)
    (j : Pf Γ (bounded y b) d) : Pf Γ (.mem y L) (max d (2^100)+128) := by
  have m := (a.values.character y).right.ap (lowerOfBound i j)
  exact pad m.pf (by omega)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem Frame.room {k : Nat} (a : Frame Γ κ L) (steps : Rank.Steps Γ b r k)
    (i : Pf Γ (.mem r κ) 24) (z : Fin n) (l : Nat)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → Frame Δ (f κ) (f L) → ∀ h, Rank.Steps Δ (f b) h (k+l) →
      Pf Δ (.mem h (f κ)) 24 → Pf Δ (.mem (f z) (f L)) (2^120)) :
    Pf Γ (.mem z L) (2^120+48*l) := by
  induction l generalizing n k with
  | zero =>
    have self : Force.extend id Γ Γ := by
      intro p hp
      rwa [renameId]
    rw [Nat.mul_zero,Nat.add_zero]
    exact body self a r steps i
  | succ l ih =>
    let P := andF (.mem r.succ 0) (.mem 0 κ.succ)
    have u := a.limit i
    have f := added P Γ
    have top := a.map f
    have st := (steps.map f).next u.opened.left.pf (top.below u.opened.right.pf)
    apply pad (d:=max 99 (2^120+48*l)+48) _ (by omega)
    refine u.elim (e:=2^120+48*l) ?_ (of_decide_eq_true rfl)
    apply done
    apply ih (n:=n+1) (k:=k+1) (z:=z.succ) top st u.opened.right.pf
    intro m Δ g j t' r b p
    rw [show k+1+l = k+l.succ by omega] at b
    exact body (f:=g ∘ Fin.succ) (comp f j) t' r b p

theorem emptyBound (h : Pf Γ (empty y) 24) (b : Fin n) : Pf Γ (bounded y b) 48 := by
  let p := HF.Formula.mem 0 y.succ
  have a : Hit Γ (.all (N p)) 24 := ⟨h,of_decide_eq_true rfl⟩
  let q := inLevelF (0 : Fin (n+1)) b.succ
  have bad : Pf (p :: Γ.map (rename Fin.succ)) .bot 27 := a.fresh.start.pf
  have out : Pf (p :: Γ.map (rename Fin.succ)) q 37 := by
    apply (extra (N q) bad).impI.classical.enlarge _ le_rfl
    have low : depth q ≤ 430 := small (dep_in ..)
    simp only [price,depth,K]; omega
  exact pad ((done out).imp.all (small (boundedDepth ..))) (by decide)

theorem Frame.emptyMember (a : Frame Γ κ L) (e : Pf Γ (empty y) 24) :
    Pf Γ (.mem y L) (2^100+176) := by
  have r := Hit.mk a.reg (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (ex (.mem 0 κ.succ)) 72 := r.right.left
  have i := added (.mem 0 κ.succ) Γ
  have h := (a.map i).into (pad p.opened.pf (by decide))
    (emptyBound (y:=y.succ) (carry i e) 0)
  refine p.elim (p:=HF.Formula.mem y L) (e:=2^100+128) ?_ (of_decide_eq_true rfl)
  exact done h

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
