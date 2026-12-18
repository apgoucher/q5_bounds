import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseBase

/-! # Two independent triples of witnesses for uniqueness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open MulAdvance (scope up carry liftSlot witness openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h y x c o b u v : Fin n}

namespace Opening

structure Data (Γ : List (HF.Formula n)) : Prop where
  env : Env Γ
  seed : Order.closed n NumberSetup.seed ∈ Γ
  sep : Order.closed n (RawSeparate.sepF P) ∈ Γ

theorem base : Data assumptions :=
  ⟨(AddSeed.env.push _).push _,List.mem_cons_self,.tail _ List.mem_cons_self⟩

open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem freshLaw {p : HF.Formula 0} (h : Order.closed n p ∈ Γ) :
    Order.closed (n+1) p ∈ Γ.map (rename Fin.succ) := by
  have a := List.mem_map_of_mem (f:=rename Fin.succ) h
  rw [Order.closed,CodeInduction.Line.rename_comp,
    show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun i => i.elim0)] at a
  exact a

open Search.Reflection.NumberLaws.Pure (Basis)

/-- The two uniqueness proofs compare the same rows. The principle giving
agreement at the endpoint depends on which closed laws are available. -/
structure Method (Γ : List (HF.Formula n)) : Prop where
  env : Basis Γ
  compare : ∀ {m : Nat} {Δ : List (HF.Formula m)} {y g h u v : Fin m},
    (∀ p : HF.Formula 0, Order.closed n p ∈ Γ → Order.closed m p ∈ Δ) →
    Pf Δ (number y) 48 → Pf Δ (first y g h) 760 → Pf Δ (advance y g h) 8000 →
    Pf Δ (entry g y u) 96 → Pf Δ (entry h y v) 96 → Pf Δ (.eq u v) 8348

theorem Method.push (s : Method Γ) (p : HF.Formula n) : Method (p :: Γ) := by
  refine ⟨s.env.push p,?_⟩
  intro m Δ y g h u v save
  exact s.compare (fun q h => save q (.tail _ h))

theorem Method.fresh (s : Method Γ) : Method (Γ.map (rename Fin.succ)) := by
  refine ⟨s.env.fresh,?_⟩
  intro m Δ y g h u v save
  exact s.compare (fun q h => save q (freshLaw h))

theorem Method.lift (s : Method Γ) (p : HF.Formula (n+3)) : Method (scope Γ p) :=
  ((s.fresh.push (ex (ex p))).fresh.push (ex p)).fresh.push p

theorem ground (s : Data Γ) : Method Γ := by
  refine ⟨⟨s.env.toEqEnv,s.env.ext⟩,?_⟩
  intro m Δ y g h u v save ny init step l r
  exact compareOutputs (d:=8000) (save _ s.seed) (save _ s.sep)
    (pad ny (by decide)) (pad init (by decide)) step (pad l (by decide)) (pad r (by decide))

theorem keep (a : Order.closed n Addition.uniqueF ∈ Γ) (p : HF.Formula (n+3)) :
    Order.closed (n+3) Addition.uniqueF ∈ scope Γ p := by
  have f : Order.closed (n+1) Addition.uniqueF ∈ ex (ex p) :: Γ.map (rename Fin.succ) :=
    .tail _ (freshLaw a)
  have g : Order.closed (n+2) Addition.uniqueF ∈
      ex p :: (ex (ex p) :: Γ.map (rename Fin.succ)).map (rename Fin.succ) :=
    .tail _ (freshLaw f)
  exact .tail _ (freshLaw g)

theorem inputs {R : HF.Formula n}
    (a : Pf Γ (andF (number x) (andF (number y) (andF (number c) R))) 0)
    (hr : depth R ≤ 120) : Pf Γ (number y) 48 ∧ Pf Γ R 72 := by
  have t := a.right (by simp only [price,K,cap,depth_and,AddAdvance.numDepth]; omega)
  have p : price (andF (number y) (andF (number c) R)) ≤ K := by
    simp only [price,K,cap,depth_and,AddAdvance.numDepth]
    omega
  exact ⟨t.left p,(t.right p).right
    (by simp only [price,K,cap,depth_and,AddAdvance.numDepth]; omega)⟩

structure Fields (Γ : List (HF.Formula n)) (g y c o b : Fin n)
    (init rows : HF.Formula n) : Prop where
  zero : Pf Γ (empty o) 24
  initial : Pf Γ init 48
  start : Pf Γ (entry g o b) 72
  last : Pf Γ (entry g y c) 96
  func : Pf Γ (functional g) 120
  steps : Pf Γ rows 120

theorem fields {s t : HF.Formula n}
    (a : Pf Γ (andF (empty o) (andF s (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) t))))) 0)
    (hs : depth s ≤ 2) (ht : depth t ≤ 96) : Fields Γ g y c o b s t := by
  have p : price (andF (empty o) (andF s (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) t))))) ≤ K := by
    simp only [price,K,cap,depth_and,AddAdvance.emptyDepth,entryDepth,functionalDepth]
    omega
  have q : price (andF s (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) t)))) ≤ K := by
    simp only [price,K,cap,depth_and,entryDepth,functionalDepth]
    omega
  have r : price (andF (entry g o b) (andF (entry g y c) (andF (functional g) t))) ≤ K := by
    simp only [price,K,cap,depth_and,entryDepth,functionalDepth]
    omega
  have m : price (andF (entry g y c) (andF (functional g) t)) ≤ K := by
    simp only [price,K,cap,depth_and,entryDepth,functionalDepth]
    omega
  have z : price (andF (functional g) t) ≤ K := by
    simp only [price,K,cap,depth_and,functionalDepth]
    omega
  have i := a.right p
  have j := i.right q
  have k := j.right r
  have l := k.right m
  exact ⟨a.left p,i.left q,j.left r,k.left m,l.left z,l.right z⟩

abbrev twice (i : Fin n) := liftSlot (liftSlot i)

theorem openBoth {L : HF.Formula (n+3)} {R : HF.Formula (n+3+3)}
    (s : Method Γ) (ny : Pf Γ (number y) 48)
    (a : Pf Γ (ex (ex (ex L))) 72) (b : Pf (scope Γ L) (ex (ex (ex R))) 72)
    (hl : depth L ≤ 128) (hr : depth R ≤ 128)
    (f : let Δ := scope (scope Γ L) R
         Method Δ → Pf Δ (number (twice y)) 48 → Pf Δ (up L) 0 → Pf Δ R 0 →
           Pf Δ (.eq (twice u) (twice v)) 8348) :
    Pf Γ (.eq u v) 8636 := by
  have t := f ((s.lift L).lift R) (carry (carry ny L) R)
    (carry (witness Γ L) R) (witness (scope Γ L) R)
  have q := openThree (p:=.eq (liftSlot u) (liftSlot v)) (u:=R) (e:=8348) b t hr
    (of_decide_eq_true rfl)
  exact openThree (p:=.eq u v) (u:=L) (e:=8492) a q hl (of_decide_eq_true rfl)

def four (Γ : List (HF.Formula 0)) :=
  (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

theorem close {Δ : List (HF.Formula 0)} {a b : HF.Formula 4}
    (t : Pf (b :: a :: four Δ) (.eq 1 0) 8636) (ha : depth a ≤ 129) (hb : depth b ≤ 129) :
    Pf Δ (.all (.all (.all (.all (a.imp (b.imp (.eq 1 0))))))) 8656 := by
  unfold four at t
  apply t.impI.impI.allI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,cap]
  omega

end Opening
end Q5Bounds.Frontend.SetProof.Iteration
end
