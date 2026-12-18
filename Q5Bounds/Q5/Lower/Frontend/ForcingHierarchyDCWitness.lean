import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDC
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

/-! # Collecting the two names in a witness to the unrestricted DC failure -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Line.Ground (beforeF inductionF progressiveF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Critical.allOrder Critical.sets Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

variable {n d e : Nat} {Γ : List (HF.Formula n)}

open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private Prepared.Part Prepared.both Prepared.one
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Order.make from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

variable {m r : Nat}
theorem renameAtomic (φ : HF.Formula r) (p c t : Fin n) (σ : Fin r → Fin n)
    (f : Fin n → Fin m) :
    rename f (atomic.translate φ p c t σ) =
      atomic.translate φ (f p) (f c) (f t) (f ∘ σ) := by
  induction φ generalizing n m with
  | bot => rfl
  | eq | mem =>
    rw [Atomic.translate,Atomic.translate,Line.rename_comp,Atomic.mapFive]
    rfl
  | imp φ ψ ih jh =>
    rw [Atomic.translate,Atomic.translate,rename,rename,rename,rename,
      Line.Ground.renameEntry,rename,ih,jh]
    rfl
  | all φ ih =>
    rw [Atomic.translate,Atomic.translate,rename,ih]
    have z : (Fin.cases 0 (Fin.succ ∘ f) : Fin (n+1) → Fin (m+1)) ∘
        Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases 0 (Fin.succ ∘ (f ∘ σ)) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [z]
    rfl

def forced (s C D R x t : Fin n) :=
  atomic.translate Critical.failure s C D (three R x t)

theorem renameForced (f : Fin n → Fin m) (s C D R x t : Fin n) :
    rename f (forced s C D R x t) = forced (f s) (f C) (f D) (f R) (f x) (f t) := by
  rw [forced,renameAtomic,SetArithmetic.three_map]
  rfl

def matrix : HF.Formula 9 :=
  andF (.mem 3 7) <| andF (.mem 4 7) <| andF (.mem 2 8) <| andF (.mem 0 5) <|
    andF (rename (three 1 2 2) Checks.formula) (forced 0 5 6 3 4 1)

def witness : HF.Formula 4 :=
  andF (rename (two 0 3) (Orders.setF Orders.carrierF)) <|
    andF (rename (two 1 3) (Orders.setF Orders.edgeF)) (telescope 4 5 matrix)

theorem witnessDepth : depth witness ≤ 614 := by
  have h := Critical.containerDepth
  change depth (telescope 2 2 witness) ≤ 620 at h
  rw [telescopeDepth] at h
  omega

theorem matrixDepth : depth (telescope 4 5 matrix) ≤ 614 := by
  have h := witnessDepth
  rw [witness,depth_and,depth_and] at h
  omega

theorem introduce (f : Fin 9 → Fin n)
    (hc : Pf Γ (rename (two (f 5) (f 8)) (Orders.setF Orders.carrierF)) d)
    (hd : Pf Γ (rename (two (f 6) (f 8)) (Orders.setF Orders.edgeF)) d)
    (hr : Pf Γ (.mem (f 3) (f 7)) d) (hx : Pf Γ (.mem (f 4) (f 7)) d)
    (hi : Pf Γ (.mem (f 2) (f 8)) d) (hs : Pf Γ (.mem (f 0) (f 5)) d)
    (ck : Pf Γ (rename (three (f 1) (f 2) (f 2)) Checks.formula) d)
    (z : Pf Γ (forced (f 0) (f 5) (f 6) (f 3) (f 4) (f 1)) d) :
    Pf Γ (bad (f 8)) (d+264) := by
  have k : Prepared.Part Γ (rename f matrix) d 120 := by
    simp only [matrix,Line.rename_and,Line.rename_comp,SetArithmetic.three_map,renameForced]
    exact Prepared.both (Prepared.one hr) <| Prepared.both (Prepared.one hx) <|
      Prepared.both (Prepared.one hi) <| Prepared.both (Prepared.one hs) <|
      Prepared.both (Prepared.one ck) (Prepared.one z)
  have h := matrixDepth
  have m := fits (h.trans (by decide))
  rw [telescopeDepth] at h
  have b := k (fits (by rw [depth_rename]; omega))
  have u := closeBlock (r:=4) (m:=5) (u:=matrix) (f:=f) b m
  let g := f ∘ shiftSlots 4 5
  have a : Prepared.Part Γ (rename g witness) (d+180) 48 := by
    rw [witness,Line.rename_and,Line.rename_and,Line.rename_comp,Line.rename_comp,
      SetArithmetic.two_map,SetArithmetic.two_map]
    exact Prepared.both (Prepared.one (pad hc (by omega)))
      (Prepared.both (Prepared.one (pad hd (by omega))) (Prepared.one u))
  have p := witnessDepth
  have e := a (fits (by rw [depth_rename]; omega))
  have v := closeBlock (r:=1) (m:=3) (u:=witness) (f:=g) e
    (fits (by rw [telescopeDepth]; omega))
  have j : g ∘ shiftSlots 1 3 = fun _ => f 8 :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [j] at v
  exact v

variable {s C D R x t i κ : Fin n}

def names (s t i R x C D T κ : Fin n) : Fin 9 → Fin n :=
  Fin.cases s (Fin.cases t (Fin.cases i (Fin.cases R (Fin.cases x
    (Fin.cases C (Fin.cases D (Fin.cases T (fun _ => κ))))))))

theorem byPair (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (hc : Pf Γ (rename (two C κ) (Orders.setF Orders.carrierF)) d)
    (hd : Pf Γ (rename (two D κ) (Orders.setF Orders.edgeF)) d)
    (hi : Pf Γ (.mem i κ) d) (hs : Pf Γ (.mem s C) d)
    (ck : Pf Γ (rename (three t i i) Checks.formula) d)
    (z : Pf Γ (forced s C D R x t) d) :
    Pf Γ (bad κ) (max 80 d + 312) := by
  let p := doubleton R.succ x.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have h : Pf Δ p 48 := get List.mem_cons_self
  have a := hc.subst Fin.succ
  have b := hd.subst Fin.succ
  have u := ck.subst Fin.succ
  have v := z.subst Fin.succ
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  rw [Line.rename_comp,SetArithmetic.three_map] at u
  rw [renameForced] at v
  have left := (E.next p).leftMem h
  have right := (E.next p).rightMem h
  have w := introduce (d:=max 80 d)
    (names s.succ t.succ i.succ R.succ x.succ C.succ D.succ 0 κ.succ)
    (pad (extra p a) (le_max_right ..)) (pad (extra p b) (le_max_right ..))
    (pad left (le_max_left ..)) (pad right (le_max_left ..))
    (pad (extra p (hi.subst Fin.succ)) (le_max_right ..))
    (pad (extra p (hs.subst Fin.succ)) (le_max_right ..))
    (pad (extra p u) (le_max_right ..)) (pad (extra p v) (le_max_right ..))
  have m : Pf Δ (rename Fin.succ (bad κ)) (max 80 d + 264) := by
    rw [bad,Line.rename_comp]
    exact w
  exact pad ((Order.make pair R x).exE m (of_decide_eq_true rfl)
    (room ((badDepth κ).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
