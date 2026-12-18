import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTablesScope

/-! # Both actual order tables belong to the graph domain

Reflect the defining predicate at the imageable first rank. The reflected
witness has an image. Extensionality identifies it with the input table,
so that the domain assertion holds for the original name. Movement then
identifies the definitions of the images at the second rank.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open GraphKit.Orders (carrierF edgeF setF)
open Measure.Pinned (Definition Equality registered carrierDef orderDef image binary renBinary)
open SetArithmetic (rename two)
open Force (Pf K ap pad get carry)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l p t η r x C D T U V C' D' : Fin n} {P : HF.Formula 2}

theorem tableIn (c : Initial.Context Γ E W R L Y κ l) (eq : Equality Γ)
    (a : Definition P) (reg : Pf Γ (registered E (.reflect (setF P))) 0)
    (src : Pf Γ (binary (setF P) U κ) 48) : Pf Γ (.mem U R) 1308 := by
  have dom : Pf Γ (image E κ) 1212 :=
    Deriv.exI (p:=entry E.succ κ.succ 0) l c.ranks.1 (of_decide_eq_true rfl)
  have found := pullOne (a.size.trans (by decide)) reg dom src
  let H := Measure.Pinned.ready (setF P) E.succ 0 κ.succ
  let Δ := H :: Γ.map (rename Fin.succ)
  have j := Order.added H Γ
  have s : depth H ≤ 500 := by
    have sz := a.size
    have h : depth (image E.succ 0) = 27 := rfl
    simp only [H,Measure.Pinned.ready,depth_and,h,binary,depth_rename]
    omega
  have pair : Pf Δ H 0 := get List.mem_cons_self
  have witness : Pf Δ (binary (setF P) 0 κ.succ) 24 :=
    pair.right (capGap (s.trans (by decide)))
  have old := carry j src
  rw [renBinary] at old
  have e := eq.map j
  have same := e.unique a.small (pad witness (by decide)) old
  have b := (c.map j).part.back
  have into : Pf Δ ((image E.succ 0).imp (.mem 0 R.succ)) 2 :=
    (b.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have low := ap into (pair.left (capGap (s.trans (by decide))))
  have ok := ap (e.eq.mem same (e.eq.refl R.succ)) low
  exact found.exE (q:=.mem U R) ok
    (fitsGap (by change depth (ex H) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)

theorem tableDomain (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C D T) (inc : ∀ q ∈ scopeTests E, q ∈ Γ) :
    Pf Γ (.mem C R) (2^238) ∧ Pf Γ (.mem D R) (2^238) := by
  have eq : Equality Γ := ⟨c.upper.eq,inc _ (.head _)⟩
  have a := tableIn (U:=C) c eq carrierDef (get (inc _ (.tail _ (.head _))))
    (pad z.carrier (by decide))
  have b := tableIn (U:=D) c eq orderDef (get (inc _ (.tail _ (.tail _ (.tail _ (.head _))))))
    z.order
  exact ⟨pad a (by decide),pad b (by decide)⟩

private theorem shiftTable (c : Initial.Context Γ E W R L Y κ l)
    (a : Definition P) (reg : Pf Γ (registered E (.move (setF P))) 0)
    (src : Pf Γ (binary (setF P) U κ) 48) (edge : Pf Γ (entry E U V) 0) :
    Pf Γ (binary (setF P) V l) 1325 := by
  have b := applyTwo (a.size.trans (by decide)) reg (pad edge (by decide)) c.ranks.1
  have sz := a.size
  have f := b.left (capGap (by simp only [depth_and,depth,binary,depth_rename]; omega))
  exact ap f src

theorem tableDescriptions (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C D T) (inc : ∀ q ∈ scopeTests E, q ∈ Γ)
    (cc : Pf Γ (entry E C C') 0) (dd : Pf Γ (entry E D D') 0) :
    Pf Γ (rename (two C' l) (setF carrierF)) 1325 ∧
    Pf Γ (rename (two D' l) (setF edgeF)) 1325 :=
  ⟨shiftTable c carrierDef (get (inc _ (.tail _ (.tail _ (.head _)))))
     (pad z.carrier (by decide)) cc,
   shiftTable c orderDef (get (inc _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
     z.order dd⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
