import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCounter

/-! # A closed countertable would be rejected by the live line tester

The bound on the search is selected after the arithmetic code for the
countertable is known. The proof must therefore provide missing rows for
every sufficiently large search bound, in any further context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MatrixEval.RejectPath
variable {ps : List (HF.Formula 5)}

def Countertables (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ {k : Nat} {x a b z : Fin n}, Query Γ f 0 x x x → Query Γ f k x a b →
    Pf Γ (number x) 512 → Pf Γ (number a) 512 → Pf Γ (number b) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ ((row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) k (g x) (g a) (g b) s → Pf Δ .bot (transferCost - 2^224)) →
    Pf Γ .bot (transferCost - 2^223)

theorem certify (fail : Countertables ps) : CertifiedRows ps := by
  intro n Γ f e paid test k x a b z q p nx na nb nz zero
  let R := row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b
  let N := R.imp .bot
  have i := Force.addContext Γ N
  have bot : Pf (N::Γ) .bot (transferCost - 2^223) := by
    have e' := Force.comp e i
    refine fail e' (paid.map i) (test.map i)
      (z:=z) (q.map i) (p.map i) (extra N nx) (extra N na) (extra N nb)
      (extra N nz) (extra N zero) (get List.mem_cons_self) ?_
    intro m Δ g j s ns h
    have w := Force.comp i j
    exact (p.map w).reject (Force.comp e w) (test.map w) ns h
  apply bot.impI.classical.enlarge _ (by decide)
  have s : depth R ≤ 197 := rowSize ..
  change max (max Strong.K (price (N.imp .bot))) (price R) ≤ Strong.K
  simp only [N,price,depth,Strong.K]
  omega

theorem fromCounter (fail : Countertables ps) : Substitute ps := by
  intro n Γ f e paid test x a b v s q p nx na nb val head stack live
  exact fromRows (certify fail) e paid test x a b v s q p nx na nb val head stack live

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
