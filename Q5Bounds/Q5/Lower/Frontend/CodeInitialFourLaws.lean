import Q5Bounds.Q5.Lower.Frontend.CodeInitialFour

/-! # The eight operation clauses of a stage certificate

The candidate result and its image come from the premises of the law.
The only entry needed beyond these premises is the edge between the
two universes. In particular no result set needs to be constructed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit
open Force (Pf get pad carry)
open Measure.Pinned (registered)
open Order.Compose (Goal done)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (Basic subF resultF)
open private Relations.allOps Relations.lawF from Q5Bounds.Embeddings.Certificate
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private GraphKit.resultDepth from Q5Bounds.Q5.Lower.GraphCertificate
variable {n : Nat} {Γ : List (HF.Formula n)} {E U W : Fin n}

private theorem resultBound (op : Basic) (U A B R : Fin n) : depth (resultF op U A B R) ≤ 50 := by
  have s := (depth_rename (NameTests.four U A B R)
    (resultF op 0 1 2 3 : HF.Formula 4)).le.trans (GraphKit.resultDepth op)
  rw [resultMap] at s
  exact s

theorem lawSize (op : Basic) : depth (Relations.lawF op) ≤ 100 := by
  have a := resultBound op (6 : Fin 9) 5 4 3
  have b := resultBound op (7 : Fin 9) 2 1 0
  have r (x y : Fin 9) : depth (subF x y) ≤ 4 := of_decide_eq_true rfl
  have t (x y z : Fin 9) : depth (entry x y z) = 24 := rfl
  simp only [Relations.lawF,depth,t]
  have := r 6 5
  have := r 6 4
  omega

theorem operation (op : Basic) (edge : Pf Γ (entry E U W) 1200)
    (law : Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0) :
    Pf Γ (rename (three U W E) (Relations.lawF op)) 1400 := by
  let Θ := (((((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  let up (x : Fin n) := x.succ.succ.succ.succ.succ.succ
  let Ξ := entry (up E) 3 0 :: entry (up E) 4 1 :: entry (up E) 5 2 ::
    resultF op (up U) 5 4 3 :: subF (up U) 4 :: subF (up U) 5 :: Θ
  have lift {m} (Δ : List (HF.Formula m)) :
      Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend up Γ Ξ := by
    have t : Force.extend up Γ Θ :=
      Force.comp (Force.comp (Force.comp (lift Γ) (lift _)) (lift _))
        (Force.comp (Force.comp (lift _) (lift _)) (lift _))
    exact fun p h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t p h))))))
  have l : Pf Ξ (entry (up E) (up U) (up W)) 1200 := carry j edge
  have a : Pf Ξ (entry (up E) 5 2) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have b : Pf Ξ (entry (up E) 4 1) 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ (entry (up E) 3 0) 0 := get List.mem_cons_self
  have s : Pf Ξ (resultF op (up U) 5 4 3) 0 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have v := moveResult op (renLaw _ j law) l (pad a (by decide)) (pad b (by decide))
    (pad r (by decide)) (by decide) (pad s (by decide))
  have g := (done v).imp.imp.imp.imp.imp.imp.all.all.all.all.all.all
  have t : depth (rename (three U W E) (Relations.lawF op)) ≤ 430 :=
    (depth_rename ..).le.trans ((lawSize op).trans (by decide))
  simp only [Relations.lawF,rename,resultMap] at t ⊢
  exact pad (g t) (by decide)

theorem operationsSize : depth (Relations.allOps Relations.lawF) ≤ 130 := by
  simp only [Relations.allOps,depth_and]
  have a := lawSize .bot
  have b := lawSize .imp
  have c := lawSize .eq
  have d := lawSize .mem
  have e := lawSize .all
  have f := lawSize .first
  have g := lawSize .lift
  have h := lawSize .const
  omega

theorem operations (edge : Pf Γ (entry E U W) 1200)
    (laws : ∀ op : Basic, Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0) :
    Pf Γ (rename (three U W E) (Relations.allOps Relations.lawF)) 2000 := by
  have l (op : Basic) := done (operation op edge (laws op))
  have g := (l .bot).leftRight ((l .imp).leftRight ((l .eq).leftRight
    ((l .mem).leftRight ((l .all).leftRight ((l .first).leftRight
      ((l .lift).leftRight (l .const)))))))
  have t : depth (rename (three U W E) (Relations.allOps Relations.lawF)) ≤ 430 :=
    (depth_rename ..).le.trans (operationsSize.trans (by decide))
  simp only [Relations.allOps,Line.rename_and] at t ⊢
  exact pad (g t) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
