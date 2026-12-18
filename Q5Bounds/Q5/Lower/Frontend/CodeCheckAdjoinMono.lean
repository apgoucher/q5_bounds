import Q5Bounds.Q5.Lower.Frontend.CodeDecideRows
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel

/-! # Preserving check rows when the witness graph is enlarged

Every predecessor entry in an old row can be reused with the same
witnesses. The second clause retains the universal statement about tags.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

private theorem sameWitness {P Q : HF.Formula (n+1)} (r : Hit Γ (ex P) d)
    (k : let Δ := P :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Hit Δ P 0 → Goal Δ Q e) :
    Goal Γ (ex Q) (max d (e+12)+48) := by
  refine r.elim ?_
  intro t
  rw [depth_rename] at t
  have b := t
  rw [depth_ex] at b
  exact (k (Order.added P Γ) r.opened (by omega)).exFresh (Order.fits t)

theorem carrySub (i : Force.extend f Γ Δ) (u : Pf Γ (sub g h) d) :
    Pf Δ (sub (f g) (f h)) d := carry i u

theorem entryMono (u : Pf Γ (sub g h) d) (r : Pf Γ (entry g a z) e) :
    Pf Γ (entry h a z) (max d e+120) := by
  have old := Hit.mk r ((entDepth g a z).trans (by decide))
  have step : Goal Γ (entry h a z) (max d e+120) := by
    apply Goal.raise (sameWitness (e:=max d 24+27) old ?_) (by omega)
    intro Δ i l
    have atPair : Pf Δ ((HF.Formula.mem 0 g.succ).imp (.mem 0 h.succ)) (d+2) :=
      ((carrySub i u).allE 0).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
    exact Goal.raise ((done l.left.pf).leftRight (done (ap atPair l.right.pf))) (by omega)
  exact step ((entDepth h a z).trans (by decide))

private theorem transferOutput {P : HF.Formula (n+1)} (u : Pf Γ (sub g h) d)
    (r : Hit Γ (ex (andF (entry g.succ b.succ 0) P)) e) :
    Goal Γ (ex (andF (entry h.succ b.succ 0) P)) (max d e+228) := by
  apply Goal.raise (sameWitness (e:=max d 24+144) r ?_) (by omega)
  intro Δ i l
  have v := entryMono (carrySub i u) l.left.pf
  exact Goal.raise ((done v).leftRight (done l.right.pf)) (by omega)

theorem reasonMono (u : Pf Γ (sub g h) d) (r : Hit Γ (reason g a t) e) :
    Goal Γ (reason h a t) (max d e+340) := by
  apply Goal.raise (sameWitness (e:=max d 24+252) r ?_) (by omega)
  intro Δ i l
  have v := transferOutput (b:=0) (carrySub i u) l.right
  exact Goal.raise ((done l.left.pf).leftRight v) (by omega)

theorem rowsMono (u : Pf Γ (sub g h) d) (r : Pf Γ (rows g a z) e) :
    Pf Γ (rows h a z) (max d e+420) := by
  have old := Hit.mk r (rowsDepth ..)
  have one : Goal Γ (firstRow h a z) (max d e+380) := by
    have l := old.left.fresh.start
    have m := reasonMono (a:=a.succ) (t:=0) (carrySub (Order.added (.mem 0 z.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  have two : Goal Γ (secondRow h a z) (max d e+380) := by
    have l := old.right.fresh.start
    have m := transferOutput (b:=0) (carrySub (Order.added (.mem 0 a.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  exact pad (one.leftRight two (rowsDepth ..)) (by omega)

theorem rowsAt (o : Pf Γ (good g) d) (e' : Pf Γ (entry g a z) e) :
    Pf Γ (rows g a z) (max (d+4) e+1) := by
  have k := Hit.mk o (goodDepth ..)
  rw [goodEq] at k
  have v := k.atSlot a
  rw [rename,rename,entryEq,rowsMap] at v
  have l := v.atSlot z
  rw [rename,entryEq,rowsMap] at l
  exact ap l.pf e'

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
