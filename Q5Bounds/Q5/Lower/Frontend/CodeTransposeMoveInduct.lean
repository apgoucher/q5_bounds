import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRegular

/-! # Ground instances for the total offset graph

The candidate filter collects existing pair codes in the upper level.
The next-output filter selects from τ, so its equation still has the
membership guard. In the induction step, transitivity of τ removes the
guard from the hypotheses at earlier keys.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

open Line.Ground (inductionF)
open SetArithmetic (two three)
open Order.Compose (ordOfReg regularAt trans)

def candidate (z τ β : Fin n) :=
  ex (andF (Table.admissible 0 τ.succ β.succ) (.mem z.succ 0))

def candidates (G M τ β : Fin n) :=
  HF.Formula.all (iffF (.mem 0 G.succ) (andF (.mem 0 M.succ) (candidate 0 τ.succ β.succ)))

def nextPoint (x G i β : Fin n) :=
  orF (.mem x β) (Table.earlier G i x)

def nextSet (j τ G i β : Fin n) :=
  HF.Formula.all (iffF (.mem 0 j.succ)
    (andF (.mem 0 τ.succ) (nextPoint 0 G.succ i.succ β.succ)))

def candidateTest : HF.Formula 3 := candidate 0 1 2
def nextTest : HF.Formula 4 := nextPoint 0 1 2 3
def totalTest : HF.Formula 3 :=
  .imp (.mem 0 1) (ex (entry 3 1 0))

def candidateRule : GroundRules.Rule :=
  GroundRules.Rule.separate candidateTest (by decide) (of_decide_eq_true rfl)
def nextRule : GroundRules.Rule :=
  GroundRules.Rule.separate nextTest (by decide) (of_decide_eq_true rfl)
def inductionRule : GroundRules.Rule :=
  GroundRules.Rule.induct totalTest (by decide) (of_decide_eq_true rfl)

abbrev nextLaw := nextRule.sentence

theorem candidateAt (law : Order.closed n candidateRule.sentence ∈ Γ) (M τ β : Fin n) :
    Pf Γ (ex (candidates 0 M.succ τ.succ β.succ)) 6 :=
  PathSeparate.reopen candidateTest (by decide) (of_decide_eq_true rfl) M (two τ β) law

theorem nextAt (law : Order.closed n nextRule.sentence ∈ Γ) (τ G i β : Fin n) :
    Pf Γ (ex (nextSet 0 τ.succ G.succ i.succ β.succ)) 8 :=
  PathSeparate.reopen nextTest (by decide) (of_decide_eq_true rfl) τ (three G i β) law

def Advance (Γ : List (HF.Formula n)) (G τ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i, Pf Δ (.mem i (f τ)) 0 → Pf Δ (Table.initial (f G) i) 256 →
      Pf Δ (ex (entry (f G).succ i.succ 0)) (2^210)

theorem Advance.map (a : Advance Γ G τ) (h : Force.extend f Γ Δ) :
    Advance Δ (f G) (f τ) := fun j => a (comp h j)

private def oldAt (G τ i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ)
    (.imp (.mem 0 τ.succ) (ex (entry G.succ.succ 1 0))))

private theorem unguard (co : Pf Γ (coordinateF τ) 0)
    (lt : Pf Γ (.mem i τ) 0) (old : Pf Γ (oldAt G τ i) 0) :
    Pf Γ (Table.initial G i) 256 := by
  let P := HF.Formula.mem 0 i.succ
  let f := Order.added P Γ
  have l := trans (s:=τ.succ) (t:=i.succ) (x:=0) (carry f (ordOfReg (regularAt co)))
    (carry f lt) (get (d:=0) List.mem_cons_self)
  have a := Hit.mk old (of_decide_eq_true rfl)
  have v := ((a.fresh.under P).ap (get (d:=0) List.mem_cons_self)).ap l
  exact pad ((done v.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem initialByInduction (law : Order.closed n inductionRule.sentence ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (step : Advance Γ G τ) :
    Pf Γ (Table.initial G τ) (2^211) := by
  let P := oldAt G.succ τ.succ 0
  let Q := HF.Formula.mem 0 τ.succ
  let f := comp (Order.added P Γ) (plusHyp _ Q)
  have v := carry f co
  rw [renCoord] at v
  have l := unguard (i:=0) (G:=G.succ) v (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self))
  have r := step f 0 (get List.mem_cons_self) l
  have a : Pf Γ (.all (P.imp (Q.imp (ex (entry G.succ.succ 1 0))))) (2^210+8) :=
    (done r).imp.imp.all (of_decide_eq_true rfl)
  have ax := Foundation.reopenAt (p:=inductionF totalTest) (two τ G) (of_decide_eq_true rfl) law
  exact pad (ap ax a) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
