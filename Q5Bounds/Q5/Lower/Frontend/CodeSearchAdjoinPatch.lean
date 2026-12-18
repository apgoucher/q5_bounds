import Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodePatch
import Q5Bounds.Q5.Lower.Frontend.CodeUniversalBlock
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseOpen

/-! # One filtered adjunction gives the two set operations

First form A = g ∪ {p}. The second conjunct chooses a subset of A
for each key v. The first projection alone gives ordinary adjunction,
even for sets without any graph structure. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Patch (covers separate selected)
open AddAdvance (patch patched patchF)
variable {n d : Nat} {Γ : List (HF.Formula n)} {g v w p A q : Fin n}

open private AddSeed.orLeft AddSeed.orRight from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase

def strong (g p A : Fin n) :=
  andF (insertAt g p A) (.all (separate p.succ g.succ 0 A.succ))

def choose (g p : Fin n) := ex (strong g.succ p.succ 0)
def sentence : HF.Formula 0 := .all (.all (choose 1 0))

private theorem bodyAt (h : Order.closed n sentence ∈ Γ) (g p : Fin n) :
    Pf Γ (choose g p) 4 :=
  Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0) (p:=choose 1 0)
    (get (d:=0) h) (two p g) (fun i => i.elim0) (by decide +kernel)

theorem ordinary : Pf [sentence] adjoinF 96 := by
  let Δ := ([sentence].map (rename Fin.succ)).map (rename Fin.succ)
  have j : Order.closed 2 sentence ∈ Δ :=
    List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)
  let B := strong (2 : Fin 3) 1 0
  have b : Pf (B :: Δ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have f := b.left (by decide +kernel)
  have t := Deriv.exFresh (p:=insertAt 2 1 0) f (by decide +kernel)
  have a := Deriv.exE (p:=B) (q:=ex (insertAt 2 1 0)) (bodyAt j 1 0)
    t (by decide +kernel) (by decide +kernel)
  exact a.allI.allI.enlarge (by decide +kernel) (by decide)

private theorem put (h : Pf Γ (insertAt g p A) 24) (q : Fin n) :
    Pf Γ ((orF (.mem q g) (.eq q p)).imp (.mem q A)) 50 := by
  have z := (h.allE q).enlarge (show _ ≤ K by exact of_decide_eq_true rfl) le_rfl
  exact z.right (of_decide_eq_true rfl)

private theorem keep (h : Pf Γ (insertAt g p A) 24) : Pf Γ (covers g A) 123 := by
  let m := HF.Formula.mem 0 g.succ
  have a := put (g:=g.succ) (p:=p.succ) (A:=A.succ) (AddSeed.raise m h) 0
  have b : Pf (m :: Γ.map (rename Fin.succ)) m 0 := get List.mem_cons_self
  have t := ap a (AddSeed.orLeft b (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem room (g v w : Fin n) : price (patch g v w) + 64 ≤ K := by
  rw [price, AddAdvance.patchDepth]
  decide

private theorem select (k : Env Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (VonNeumannArithmetic.ordered v w p) 24) (h : Pf Γ (strong g p A) 0) :
    Pf Γ (patch g v w) 655 := by
  have ins := h.left (of_decide_eq_true rfl)
  have e := h.right (of_decide_eq_true rfl)
  have sub : Pf Γ (separate p g v A) 26 := (e.allE v).enlarge (of_decide_eq_true rfl) le_rfl
  have m := ap (put ins p) (AddSeed.orRight (k.refl p) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  let u := selected p.succ g.succ v.succ A.succ 0
  have s : Patch.State (u :: Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ 0 :=
    ⟨k.next u,AddSeed.raise u f,AddSeed.raise u d,
      AddSeed.raise u (pad m (by decide)),AddSeed.raise u (keep ins),get List.mem_cons_self⟩
  have z : price (patch g v w) ≤ K := (Nat.le_add_right _ _).trans (room g v w)
  have a := Deriv.exFresh (p:=patched g.succ v.succ w.succ 0) s.finish z
  exact Deriv.exE (p:=u) (q:=patch g v w) sub a (of_decide_eq_true rfl) (room g v w)

private theorem code (k : Env Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (VonNeumannArithmetic.ordered v w p) 24) (a : Order.closed n sentence ∈ Γ) :
    Pf Γ (patch g v w) 703 := by
  let B := strong g.succ p.succ 0
  have s := select (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ) (A:=0) (k.next B)
    (AddSeed.raise B f) (AddSeed.raise B d) (get List.mem_cons_self)
  exact Deriv.exE (p:=B) (q:=patch g v w) (bodyAt a g p) s
    (of_decide_eq_true rfl) (room g v w)

private theorem make (k : Env Γ) (f : Pf Γ (functional g) 0) (v w : Fin n)
    (a : Order.closed n sentence ∈ Γ) : Pf Γ (patch g v w) 751 := by
  let u := VonNeumannArithmetic.ordered v.succ w.succ 0
  have j : Order.closed (n+1) sentence ∈ u :: Γ.map (rename Fin.succ) :=
    .tail _ (Iteration.Opening.freshLaw a)
  have b := code (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=0)
    (k.next u) (AddSeed.raise u f) (get List.mem_cons_self) j
  exact Deriv.exE (p:=u) (q:=patch g v w) (makePairs k.pair v w) b
    (of_decide_eq_true rfl) (room g v w)

theorem graphUpdate : Pf (sentence :: AddSeed.theory) patchF 765 := by
  have k := (AddSeed.env.push sentence).fresh.fresh.fresh.push (functional 2)
  have base : Order.closed 0 sentence ∈ sentence :: AddSeed.theory := List.mem_cons_self
  have j := Iteration.Opening.freshLaw (Iteration.Opening.freshLaw (Iteration.Opening.freshLaw base))
  have q := make (g:=2) k (get List.mem_cons_self) 1 0 (.tail _ j)
  apply q.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,functionalDepth,AddAdvance.patchDepth,K,cap]
  decide

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
