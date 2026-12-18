import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUpper

/-! # Transitivity of a hierarchy level at an ordinal

Opening the level equation at x gives a single earlier level
containing all members of x. Open that earlier level at y ∈ x.
Its own supporting index lies below the original ordinal, so the
forward level equation puts y back in the original level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Order.Compose
open Force (Pf pad get carry comp)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
variable {n d : Nat} {Γ : List (HF.Formula n)} {L U V γ x y : Fin n}

private theorem earlier (l : Pf Γ (level γ U) 60) (mem : Pf Γ (.mem x U) 32)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t W, Pf Δ (.mem t (f γ)) 24 → Pf Δ (level t W) 60 → Pf Δ (sub (f x) W) 24 →
        Pf Δ (.mem (f y) (f V)) d) : Pf Γ (.mem y V) (d+256) := by
  have A := (Hit.mk l (small (levelDepth ..))).graph
  let P := record 0 γ.succ U.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).justify (x:=x.succ) (carry (Order.added P Γ) mem)
  let D := andF (.mem 0 γ.succ.succ) (subsetAt (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renGood] at G
  let Q := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (sub x.succ.succ.succ 0)
  have J := G.push Q
  rw [renGood] at J
  have i := comp (comp (Order.added P Γ) (Order.added D _)) (Order.added Q _)
  have u := C.opened.right.opened
  have result := use i 1 0 (C.opened.left.push Q).pf (levelOf J u.left.pf) u.right.pf
  exact pad (A.elim (C.elim (C.opened.right.elim (done result))) (of_decide_eq_true rfl))
    (by omega)

private theorem memberBelow (a : Enclose.Upper Γ L) (o : Pf Γ (ordinalFormula γ) 0)
    (l : Pf Γ (level γ U) 0) (mx : Pf Γ (.mem x U) 0) (my : Pf Γ (.mem y x) 0) :
    Pf Γ (.mem y U) (488 + 256 + 256) := by
  refine earlier (d:=488+256) (pad l (by decide)) (pad mx (by decide)) ?_
  intro m Δ f i t W low atT inc
  have q : Hit Δ (sub (f x) W) 24 := ⟨inc,of_decide_eq_true rfl⟩
  have h : Pf Δ (.mem (f y) W) 32 :=
    pad ((q.atSlot (f y)).ap (e:=0) (carry i my)).pf (by decide)
  refine earlier (d:=488) atT h ?_
  intro k Θ g j s S ts atS subY
  have both := comp i j
  have moved := carry both l
  rw [renLevel] at moved
  have ord := carry both o
  rw [renOrd] at ord
  have sg := Order.Compose.trans (t:=g t) (x:=s) ord (carry j low) ts
  exact (a.map both).send (t:=s) (w:=S) (x:=g (f y)) (pad sg (by decide)) atS subY moved

theorem levelTransitive (a : Enclose.Upper Γ L) (o : Pf Γ (ordinalFormula γ) 0)
    (l : Pf Γ (level γ U) 0) : Pf Γ (transitiveFormula U) (2^230) := by
  let X := HF.Formula.mem 0 U.succ
  let Y := HF.Formula.mem 0 (Fin.succ (0 : Fin (n+1)))
  let Δ := X :: Γ.map (rename Fin.succ)
  have i := Order.added X Γ
  have j := Order.added Y Δ
  have k := comp i j
  have m : Pf Δ X 0 := get List.mem_cons_self
  have v := carry k l
  rw [renLevel] at v
  have o' := carry k o
  rw [renOrd] at o'
  have b := memberBelow (x:=1) (y:=0) (a.map k) o' v (carry j m) (get List.mem_cons_self)
  have proof : Order.Compose.Goal Γ (transitiveFormula U) (488+256+256+12) :=
    (done b).imp.all.imp.all
  exact pad (proof (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
