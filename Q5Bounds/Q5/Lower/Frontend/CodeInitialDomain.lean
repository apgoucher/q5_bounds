import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
import Q5Bounds.Embeddings.Certificate

/-! # Membership and domain of the stage graph

For membership use the two given entries directly, in either direction.
For the domain clause, open an image only for the queried subset. Its
subset and membership assertions follow by moving the two binary
predicates along the same edges, and graph functionality handles every
other candidate for that image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit
open Force (Pf get ap pad carry)
open Measure.Pinned (registered image)
open Order.Compose (Hit Goal done)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (subF)
open private Relations.membershipF Relations.domainF from Q5Bounds.Embeddings.Certificate
variable {n : Nat} {Γ : List (HF.Formula n)} {E U W A Y : Fin n}

private theorem uniqueAt (fn : Pf Γ (functional E) 0) (row : Pf Γ (entry E A Y) 0) :
    Pf Γ (.all (.imp (entry E.succ A.succ 0) (.eq Y.succ 0))) 12 := by
  have f : Hit Γ (functional E) 0 := ⟨fn,of_decide_eq_true rfl⟩
  have k : Hit (Γ.map (rename Fin.succ))
      ((entry E.succ A.succ Y.succ).imp ((entry E.succ A.succ 0).imp (.eq Y.succ 0))) 6 :=
    ((f.atSlot A).atSlot Y).fresh
  have i : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  exact pad ((done (k.ap (carry i row)).pf).all (of_decide_eq_true rfl)) (by decide)

private def output (E U W A Y : Fin n) :=
  andF (entry E A Y) (andF (subF W Y) (andF ((HF.Formula.mem A U).imp (.mem Y W))
    (.all (.imp (entry E.succ A.succ 0) (.eq Y.succ 0)))))

private theorem atImage (fn : Pf Γ (functional E) 0) (edge : Pf Γ (entry E U W) 1200)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0)
    (sub : Pf Γ (subF U A) 0) (row : Pf Γ (entry E A Y) 0) :
    Pf Γ (output E U W A Y) 1500 := by
  have incl : Pf Γ ((subF U A).imp (subF W Y)) 1324 :=
    (applyTwo (by decide) subsets edge (pad row (by decide))).left (of_decide_eq_true rfl)
  have mem : Pf Γ ((HF.Formula.mem A U).imp (.mem Y W)) 1324 :=
    (applyTwo (by decide) relate (pad row (by decide)) edge).left (of_decide_eq_true rfl)
  have p := (done row).leftRight ((done (ap incl sub)).leftRight
    ((done mem).leftRight (done (uniqueAt fn row))))
  exact pad (p (of_decide_eq_true rfl)) (by decide)

theorem domain (fn : Pf Γ (functional E) 0) (edge : Pf Γ (entry E U W) 1200)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0)
    (total : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ A, Pf Δ (subF (f U) A) 0 → Pf Δ (image (f E) A) (2^230)) :
    Pf Γ (rename (three U W E) Relations.domainF) (2^230+3000) := by
  let P := subF U.succ 0
  let Θ := P :: Γ.map (rename Fin.succ)
  let D := entry E.succ.succ 1 0
  let Ξ := D :: Θ.map (rename Fin.succ)
  let Q := ex (output E.succ.succ U.succ.succ W.succ.succ 1 0)
  have a := Order.added P Γ
  have b := Order.added D Θ
  have i := Force.comp a b
  have sub : Pf Θ P 0 := get List.mem_cons_self
  have hit : Hit Θ (image E.succ 0) (2^230) :=
    ⟨total a 0 sub,of_decide_eq_true rfl⟩
  have grant := atImage (E:=E.succ.succ) (U:=U.succ.succ) (W:=W.succ.succ) (A:=1) (Y:=0)
    (carry i fn) (carry i edge) (renLaw (f:=Fin.succ ∘ Fin.succ) _ i relate)
    (renLaw (f:=Fin.succ ∘ Fin.succ) _ i subsets)
    (carry b sub) (get List.mem_cons_self)
  have proof : Order.Compose.Goal Ξ (rename Fin.succ Q) 1512 := by
    refine Order.Compose.Goal.witness (d:=1500) 0 ?_
    exact done grant
  have ready := hit.elim (p:=Q) proof
  exact pad (ready.imp.all (of_decide_eq_true rfl)) (by decide)

theorem membership (W : Fin n)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0) (U : Fin n) :
    Pf Γ (rename (three U W E) Relations.membershipF) 1000 := by
  let Θ := (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)
  let u := U.succ.succ.succ.succ
  let e := E.succ.succ.succ.succ
  let Ξ := entry e 1 0 :: entry e 3 2 :: subF u 1 :: HF.Formula.mem 3 u :: Θ
  have lift {m} (Δ : List (HF.Formula m)) :
      Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend (fun x : Fin n => x.succ.succ.succ.succ) Γ Ξ := by
    have t : Force.extend (fun x : Fin n => x.succ.succ.succ.succ) Γ Θ :=
      Force.comp (Force.comp (lift Γ) (lift _)) (Force.comp (lift _) (lift _))
    exact fun p h => .tail _ (.tail _ (.tail _ (.tail _ (t p h))))
  have x : Pf Ξ (entry e 3 2) 0 := get (.tail _ List.mem_cons_self)
  have y : Pf Ξ (entry e 1 0) 0 := get List.mem_cons_self
  have v := applyTwo (by decide) (renLaw _ j relate) x y
  exact pad ((done v).imp.imp.imp.imp.all.all.all.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
