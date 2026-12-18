import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCCase

/-! # Reflect a failure of the stage condition

Move existence of a counterexample from κ to its image. Reflection supplies
a counterexample in the graph domain R. Move this bounded existential back
along the pair of edges W ↦ R and κ ↦ l. No inverse for a witness is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready renBinary bothWays)
open Source.Forcing.Realize.Critical (caseDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Premise (atIndex)
variable {n : Nat} {Γ : List (HF.Formula n)} {E κ l W R : Fin n} {P : HF.Formula 2}

private theorem unbounded (P : HF.Formula 2) (x : Fin n) :
    atIndex (ex P) x = ex (binary P 0 x.succ) := by
  rw [atIndex,Line.rename_ex,binary]
  rfl

private theorem boundedPair (P : HF.Formula 2) (R x : Fin n) :
    binary (boundedBy P) R x = ex (andF (.mem 0 R.succ) (binary P 0 x.succ)) := by
  rw [binary,boundedBy,Line.rename_ex,Line.rename_and,Line.rename_comp]
  have h : (Fin.cases 0 (Fin.succ ∘ two R x) : Fin 3 → Fin (n+1)) ∘
      (Fin.cases 0 (fun i : Fin 1 => i.succ.succ)) = two 0 x.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [h]
  rfl

private theorem sizeReady (s : depth P ≤ 510) (E x l : Fin n) :
    depth (ready P E x l) ≤ 540 := by
  have sz : depth (image E x) = 27 := rfl
  simp only [ready,depth_and,sz,binary,depth_rename]
  omega

private theorem reflectInto (s : depth P ≤ 510) (lr : Pf Γ (.mem l R) 800)
    (dom : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (pull : Pf Γ (registered E (.reflect P)) 0)
    (src : Pf Γ (ex (binary P 0 l.succ)) 1264) :
    Pf Γ (binary (boundedBy P) R l) 2000 := by
  have dl : Pf Γ (image E l) 801 :=
    ap (u:=.mem l R) (v:=image E l)
      ((dom.allE l).enlarge (of_decide_eq_true rfl) le_rfl) lr
  let F := binary P 0 l.succ
  let H := ready P E.succ 0 l.succ
  have sz := sizeReady s E.succ 0 l.succ
  have reflected : Pf Γ (ex H) 1312 := by
    have i := Order.added F Γ
    have t := pullOne (Q:=P) (k:=0) (x:=0) (u:=l.succ) (s.trans (by decide))
      (renLaw _ i pull) (carry i dl) (get List.mem_cons_self)
    refine src.exE (e:=849) ?_ (fitsGap ?_) (fitsGap ?_)
    · simp only [H,Line.rename_ex,ready,Line.rename_and,renBinary]
      exact t
    · simp only [depth_ex,binary,depth_rename]; omega
    · rw [depth_ex]; exact (Nat.add_le_add_right sz _).trans (by decide)
  let Δ := H :: Γ.map (rename Fin.succ)
  have i := Order.added H Γ
  have cov : Pf Δ (covered E.succ R.succ) 0 := carry i back
  have h : Pf Δ (ready P E.succ 0 l.succ) 0 := get List.mem_cons_self
  have inside := ap (u:=image E.succ 0) (v:=.mem 0 R.succ)
    ((cov.allE 0).enlarge (of_decide_eq_true rfl) le_rfl)
    (h.left (capGap (sz.trans (by decide))))
  have pair := inside.andI (h.right (capGap (sz.trans (by decide))))
    (capGap (by simp only [depth_and,depth,binary,depth_rename]; omega))
  rw [boundedPair]
  have out := pair.exFresh (capGap (by
    simp only [depth_ex,depth_and,depth,binary,depth_rename]; omega))
  apply pad (reflected.exE out (fitsGap ?_) (fitsGap ?_)) (by decide)
  · rw [depth_ex]; exact (Nat.add_le_add_right sz _).trans (by decide)
  · simp only [depth_ex,depth_and,depth,binary,depth_rename]; omega

private theorem reflectExists (s : depth P ≤ 510)
    (kl : Pf Γ (entry E κ l) 1200) (lr : Pf Γ (.mem l R) 800)
    (wr : Pf Γ (entry E W R) 0) (dom : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (send : Pf Γ (registered E (.move (ex P))) 0)
    (pull : Pf Γ (registered E (.reflect P)) 0)
    (ret : Pf Γ (registered E (.move (boundedBy P))) 0)
    (src : Pf Γ (ex (binary P 0 κ.succ)) 0) :
    Pf Γ (ex (andF (.mem 0 W.succ) (binary P 0 κ.succ))) 2100 := by
  rw [← unbounded] at src
  have moved := applyOne (P:=ex P) (by rw [depth_ex]; omega) send kl src
  rw [unbounded] at moved
  have result := reflectInto s lr dom back pull moved
  have sb : depth (boundedBy P) ≤ 600 := by
    simp only [boundedBy,depth_ex,depth_and,depth,depth_rename]; omega
  have a := applyTwo sb ret (pad wr (Nat.zero_le _)) kl
  have b := a.right (capGap (by simp only [depth_and,depth,binary,depth_rename]; omega))
  rw [← boundedPair]
  exact pad (ap b result) (by decide)

attribute [local irreducible] stageCase
local notation "Q" => HF.Formula.imp stageCase HF.Formula.bot

theorem allCases (kl : Pf Γ (entry E κ l) 1200) (lr : Pf Γ (.mem l R) 800)
    (wr : Pf Γ (entry E W R) 0) (dom : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (send : Pf Γ (registered E (.move (ex Q))) 0)
    (pull : Pf Γ (registered E (.reflect Q)) 0)
    (ret : Pf Γ (registered E (.move (boundedBy Q))) 0)
    (cases : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ γ, Pf Δ (.mem γ (f W)) 0 →
        Pf Δ (binary stageCase γ (f κ)) (2^237)) :
    Pf Γ (.all (binary stageCase 0 κ.succ)) (2^238) := by
  have sz := caseDepth
  let X := ex (binary Q 0 κ.succ)
  let H := andF (.mem 0 W.succ) (binary Q 0 κ.succ)
  let Δ := H :: (X :: Γ).map (rename Fin.succ)
  have a : Pf (X :: Γ) (ex H) 2100 :=
    reflectExists (P:=Q) (by simp only [depth]; omega)
      (Order.extra X kl) (Order.extra X lr) (Order.extra X wr)
      (Order.extra X dom) (Order.extra X back)
      (Order.extra X send) (Order.extra X pull) (Order.extra X ret)
      (get List.mem_cons_self)
  have h : Pf Δ (andF (.mem 0 W.succ) (binary Q 0 κ.succ)) 0 := get List.mem_cons_self
  have small : depth (andF (.mem 0 W.succ) (binary Q 0 κ.succ)) ≤ 540 := by
    simp only [depth_and,depth,binary,depth_rename]; omega
  have lft := h.left (capGap (small.trans (by decide)))
  have rgt : Pf Δ ((binary stageCase 0 κ.succ).imp .bot) 24 :=
    h.right (capGap (small.trans (by decide)))
  have i := Force.comp (Force.addContext Γ X) (Order.added H (X :: Γ))
  have j := Force.comp i (Force.addContext Δ (.mem 0 W.succ))
  have yes : Pf Δ (binary stageCase 0 κ.succ) (24 + 2^237) :=
    (cases j 0 (get List.mem_cons_self)).inlineProof lft
  have no : Pf (X :: Γ) .bot (2^237 + 100) := by
    apply pad (a.exE (q:=.bot) (ap rgt yes) (fitsGap ?_) (of_decide_eq_true rfl)) (by decide)
    rw [depth_ex]; exact (Nat.add_le_add_right small _).trans (by decide)
  have dbl : Pf Γ (.all (((binary stageCase 0 κ.succ).imp .bot).imp .bot)) (2^237 + 110) := by
    change Pf ((HF.Formula.imp (.all (((binary stageCase 0 κ.succ).imp .bot).imp .bot)) .bot)
      :: Γ) .bot (2^237 + 100) at no
    apply no.impI.classical.enlarge _ (by decide)
    simp only [price,K,depth,binary,depth_rename]; omega
  apply dbl.fresh.classical.allI.enlarge _ (by decide)
  simp only [price,K,depth,binary,depth_rename]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
