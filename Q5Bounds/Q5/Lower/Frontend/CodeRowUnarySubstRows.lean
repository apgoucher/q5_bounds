import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter

/-! # Reading substitution at a failed comparison

The same scan certifies two independent facts. The vector can supply an
assignment and the formulas agree at that assignment. Either failure is
enough to produce a rejection table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Recognize (site)
open Row.Rejection (lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)

open Strong (Pf get carry pad extra)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c z : Fin n} {g : Fin n → Fin m}

def request (formula : Bool) (U T D N v z x y : Fin n) :=
  if formula then compare true U T D N v z x y else valid U T N v

theorem requestSize (formula : Bool) (U T D N v z x y : Fin n) :
    depth (request formula U T D N v z x y) ≤ 196 := by
  cases formula
  · exact (validSize ..).trans (by decide)
  exact compareSize ..

def Countertables : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {formula : Bool}
    {c d v x y r z : Fin n},
    Force.extend f Rejection.seeded Γ → Paid Γ additional →
    Pf Γ (numeralF (f 5) 31) 0 → Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (number c) 512 → Pf Γ (number d) 512 → Pf Γ (number v) 512 →
    Pf Γ (number x) 512 → Pf Γ (number y) 512 →
    Pf Γ ((request formula (f (site 2)) (f (site 4)) (f (site 3)) d v z x y).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Rejection.Probe.One.Counter.Missing Δ (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g v) (g r) s →
      Pf Δ .bot (2^239+4096)) →
    Pf Γ .bot (2^239+2^237)

theorem Data.result (h : Data Γ f c) (fees : Paid Γ additional)
    (run : Countertables) (formula : Bool) (nz : Pf Γ (number z) 0)
    (ez : Pf Γ (empty z) 0) :
    Pf Γ (request formula (f (loc (site 2))) (f (loc (site 4))) (f (loc (site 3)))
      (f 1) (f 5) z (f 0) (f (loc 10))) (2^239+2^238) := by
  let P := request formula (f (loc (site 2))) (f (loc (site 4))) (f (loc (site 3)))
    (f 1) (f 5) z (f 0) (f (loc 10))
  let R := P.imp .bot
  let e := Force.addContext Γ R
  have w := h.map e
  have p := w.parts
  have bad : Pf (R :: Γ) .bot (2^239+2^237) := by
    refine run (f:=f ∘ loc) (formula:=formula) (c:=c) (d:=f 1) (v:=f 5)
      (x:=f 0) (y:=f (loc 10)) (r:=f 2) (z:=z)
      (Force.comp toRow w.ctx) (fees.map e) w.tag (extra R nz) (extra R ez)
      (w.header.left.enlarge (by decide) (by decide))
      (p.2.2.left.enlarge (by decide) (by decide))
      (p.1.left.enlarge (by decide) (by decide))
      (p.2.2.right.enlarge (by decide) (by decide))
      (w.header.right.enlarge (by decide) (by decide)) (get List.mem_cons_self) ?_
    intro m Δ g i s ns miss
    refine refute31 (w.map i) ns ?_
    intro k Θ l j a
    exact miss j (lookupBase.map (Force.comp toRow a.ctx))
  change Pf Γ P _
  apply bad.impI.classical.enlarge _ (by decide)
  have hp : depth P ≤ 196 := requestSize ..
  change max (max Strong.K (price (R.imp .bot))) (price P) ≤ Strong.K
  simp only [R,price,depth,Strong.K]
  omega

theorem fromCountertables (run : Countertables) : Rows := by
  apply AtZero.rows
  intro n Γ f c z h fees nz ez
  exact ⟨h.result fees run true nz ez,h.result fees run false nz ez⟩

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
