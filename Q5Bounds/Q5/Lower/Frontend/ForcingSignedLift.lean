import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPut

/-! Insert a first-projection row and lift an assignment graph over a new variable. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Prepared (shiftSlots telescope openBlock)
variable {p v t w : Fin n}
local notation "ord" => VonNeumannArithmetic.ordered

private theorem getFirst (E : EqEnv Γ) (a : Pf Γ (ord y x p) 24)
    (b : Pf Γ (ord p t w) 24) (c : Hit Γ (payload (formula .first) w U A B) 144) :
    Pf Γ (.eq t y) 2500 := by
  let f := shiftSlots n 3
  let L := andF (ord (2:Fin (n+3)) 1 0) (ord 0 2 (f w))
  have j : Force.extend f Γ (L :: Γ.map (rename f)) := fun _ h =>
    .tail _ (List.mem_map_of_mem h)
  have j' : Hit (L :: Γ.map (rename f)) L 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have q : payload (formula .first) w U A B = telescope n 3 L := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered, telescope]
    rfl
  rw [q] at c
  obtain ⟨eq,_,eq'⟩ := nested (E.map j) (x:=f y) (y:=f x) (p:=f p) (t:=0) (z:=f t)
    (A:=2) (B:=1) (v:=2) (w:=f w) (carry j a) j'.left.pf (carry j b)
    (Force.pad j'.right.pf (by decide))
  exact Force.pad (openBlock (m:=3) (n:=n) (v:=.eq t y) (u:=L) c.pf ((E.map j).trans eq' eq)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem atOld (E : EqEnv Γ) (r : Reads Γ A x z k)
    (eq : Pf Γ (.eq y x) 1800) (v : Pf Γ (.eq t w) 1800)
    (read : Pf Γ (entry A y w) 48) :
    Pf Γ (.eq t z) (k+4096) := by
  have k' : ∀ j, Pf Γ (.eq (three A y w j) (three A x t j)) 1805 :=
    Fin.cases (Force.pad (E.refl _) (by decide)) (Fin.cases (Force.pad eq (by decide))
      (Fin.cases (E.symm v) fun j => j.elim0))
  have swap := E.substitute (entry (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three A y w) (three A x t) k'
  have sm : depth (entry (0 : Fin 3) 1 2) = 24 := rfl
  rw [sm, Order.renameEntry, Order.renameEntry] at swap
  have result : Pf Γ (entry A x t) 2300 := Force.pad (Force.ap swap read) (by decide)
  let P := entry A x t
  have h := r.unique (Force.addContext Γ P) t (get List.mem_cons_self)
  exact Force.pad (h.inlineProof result) (by omega)

private theorem getLift (E : EqEnv Γ) (r : Reads Γ A x z k)
    (a : Pf Γ (ord y x p) 24) (b : Pf Γ (ord p t w) 24)
    (c : Hit Γ (payload (formula .lift) w U A B) 144) :
    Pf Γ (.eq t z) (k+4600) := by
  let f := shiftSlots n 4
  let L := andF (ord (3:Fin (n+4)) 2 1) (andF (ord 1 0 (f w)) (entry (f A) 2 0))
  have j : Force.extend f Γ (L :: Γ.map (rename f)) := fun _ h =>
    .tail _ (List.mem_map_of_mem h)
  have j' : Hit (L :: Γ.map (rename f)) L 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have q : payload (formula .lift) w U A B = telescope n 4 L := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry, telescope]
    rfl
  rw [q] at c
  obtain ⟨_,eq,eq'⟩ := nested (E.map j) (x:=f y) (y:=f x) (p:=f p) (t:=1) (z:=f t)
    (A:=3) (B:=2) (v:=0) (w:=f w) (carry j a) j'.left.pf (carry j b) j'.right.left.pf
  have out := atOld (E.map j) (r.map j) eq eq' j'.right.right.pf
  exact Force.pad (openBlock (m:=4) (n:=n) (v:=.eq t z) (u:=L) c.pf out
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem firstReads (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output .first U A B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k) (o : Pf Γ (ord y x p) 24) :
    Reads Γ R p y (k+2^16) := by
  constructor
  · have d := a.pair ly low o
    refine Force.pad (writeEntry (a.grow (by omega : k ≤ k+33)) pair law d (Force.pad ly (by omega)) ?_) (by omega)
    intro m Δ f i w b
    exact Force.pad (putFirst (y:=f y) (x:=f x) (p:=f p) (w:=w) (carry i o) b) (by omega)
  · intro m Δ f j t hit
    have c := carry j law
    rw [outputMap] at c
    refine Force.pad (readEntry (d:=2500) (y:=f y) c hit ?_) (by omega)
    intro l Ξ g u w b v
    have jk := Force.comp j u
    exact getFirst (a.eqs.map jk) (p:=g (f p)) (x:=g (f x)) (y:=g (f y))
      (t:=g t) (w:=w) (carry jk o) b v

theorem liftReads (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output .lift U A B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k) (o : Pf Γ (ord y x p) 24)
    (lz : Pf Γ (.mem z U) k) (r : Reads Γ A x z k) :
    Reads Γ R p z (k+2^16) := by
  constructor
  · have d := a.pair ly low o
    refine Force.pad (writeEntry (a.grow (by omega : k ≤ k+33)) pair law d (Force.pad lz (by omega)) ?_) (by omega)
    intro m Δ f i w b
    exact Force.pad (putLift (y:=f y) (x:=f x) (p:=f p) (w:=w) (z:=f z)
      (carry i o) b (carry i r.hit)) (by omega)
  · intro m Δ f j t hit
    have c := carry j law
    rw [outputMap] at c
    refine Force.pad (readEntry (d:=k+4600) (y:=f z) c hit ?_) (by omega)
    intro l Ξ g u w b v
    have jk := Force.comp j u
    exact getLift (a.eqs.map jk) (r.map jk) (p:=g (f p)) (x:=g (f x)) (y:=g (f y))
      (t:=g t) (w:=w) (carry jk o) b v

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
