import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacQuery
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCounter
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacClose

/-! # Vacuity from a substitution test at the whole formula

Only the formula's root is requested. A failed comparison at the
designated implication child must therefore give a countertable
omitting the root. The comparator and its stack alignment here are
the same ones used for ordinary instances.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special (Query Missing transferCost)
open Special.Alignment (row rowUse rowSize freeBy zeroAlign rowCost)
open MatrixEval.RejectPath
open private stepMap from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRowAt

def DeletedCountertables (ps : List (HF.Formula 5)) (k : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ {z x : Fin n}, Position Γ k (f 10) x → Pf Γ (number (f 10)) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ ((row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) 1 (g z) (g (f 10)) (g (f 10)) s →
      Pf Δ .bot (transferCost - 2^224)) →
    Pf Γ .bot (transferCost - 2^223)

theorem projected (fail : DeletedCountertables ps k)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (q : Query Γ f 1 z (f 10) (f 10)) (ix : Position Γ k (f 10) x)
    (nz : Pf Γ (number z) 0) (ez : Pf Γ (empty z) 0) :
    Pf Γ (row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x) rowCost := by
  let R := row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x
  let N := R.imp .bot
  have i := Force.addContext Γ N
  have bot : Pf (N::Γ) .bot (transferCost - 2^223) := by
    have e' := Force.comp e i
    refine fail e' (paid.map i) (test.map i) (ix.map i) (MP.numMap e' rootNum)
      (extra N nz) (extra N ez) (get List.mem_cons_self) ?_
    intro m Δ g j s ns h
    have w := Force.comp i j
    exact (q.map w).reject (Force.comp e w) (test.map w) ns h
  apply bot.impI.classical.enlarge _ (by decide)
  have s : depth R ≤ 197 := rowSize ..
  change max (max Strong.K (price (N.imp .bot))) (price R) ≤ Strong.K
  simp only [N,price,depth,Strong.K]
  omega

variable {T h τ : Fin n}

theorem inserted (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (stack : Pf Γ (ordered h (f 9) τ) 0) (live : Pf Γ (.mem τ (f (site 2))) 0)
    (zero : Pf Γ (empty z) 0)
    (record : Pf Γ (row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x) rowCost) :
    Pf Γ (step k (sat (f (site 2)) (f (site 3)) x (f 9))
      (sat (f (site 2)) (f (site 3)) x τ)) (rowCost+34) := by
  let U := f (site 2)
  let T := f (site 4)
  let D := f (site 3)
  have A := lookupBase.map e
  have G := decoderGround.map e
  have l : Pf Γ (.mem τ U) 8192 := pad live (by decide)
  have r : Pf Γ (.mem (f 9) U) 8192 := carry e liveAssignment
  have u : Pf Γ (Special.Alignment.free T τ (f 9)) (2^231+74) := by
    refine freeBy A G (Refl.terms e) l r ?_
    intro m Δ g i w a nw tag
    have c := carry i stack
    rw [Order.renameOrdered] at c
    intro k Θ j ext y
    exact explicitTail (A.map i) (G.map i) (pad c (by decide))
      (DecoderArithmetic.Values.closedMap i paid.adjoin) nw tag ext y
  have b : Pf Γ (Special.Alignment.hole false T τ (f 9) z z) 2 :=
    (get (Γ:=.bot :: Γ) (p:=.bot) (d:=0) List.mem_cons_self).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have w : Pf Γ (law (sat U D x τ) (sat U D x (f 9))) (rowCost+10) :=
    pad (rowUse record (zeroAlign zero l r u b)) (by decide)
  have sm : price (law (sat U D x τ) (sat U D x (f 9))) ≤ Strong.K := by
    apply fit
    simp only [law,depth_and,depth,satDepth]
    decide
  unfold step
  split
  · exact w.right sm
  · exact w.left sm

theorem fromDeleted (hk : k = 2 ∨ k = 4) (fail : DeletedCountertables ps k) : Stable ps k := by
  intro n Γ f e paid test tag x ix h τ _ stack live
  let P := andF (number (0 : Fin (n+1))) (empty 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  let E := empty (0 : Fin (n+1))
  let N := number (0 : Fin (n+1))
  let Δ := N :: E :: Θ
  have j := Force.comp (Strong.bind Γ P) (Force.comp (Force.addContext Θ E)
    (Force.addContext (E::Θ) N))
  have nz : Pf Δ N 0 := get List.mem_cons_self
  have ez : Pf Δ E 0 := get (.tail _ List.mem_cons_self)
  have q := wholeQuery (f:=Fin.succ ∘ f) (z:=0) (k:=20+k) (by omega) (by omega)
    (MP.Tag.mapLit (f:=((id ∘ id) ∘ Fin.succ)) (x:=f 5) j tag) nz ez
  have recd := projected fail (f:=Fin.succ ∘ f) (Force.comp e j) (paid.map j)
    (test.map j) q (ix.map j) nz ez
  have st := carry j stack
  rw [Order.renameOrdered] at st
  let Q := step k (sat (f (site 2)) (f (site 3)) x (f 9)) (sat (f (site 2)) (f (site 3)) x τ)
  have t : Pf Δ (rename Fin.succ Q) (rowCost+34) := by
    unfold Q; rw [stepMap]
    exact inserted (f:=Fin.succ ∘ f) (z:=0) (Force.comp e j) (paid.map j) st
      (carry j live) ez recd
  have b : Pf Θ P 0 := get List.mem_cons_self
  have p : price P ≤ Strong.K := of_decide_eq_true rfl
  have sq : price Q + 64 ≤ Strong.K := by
    unfold Q step
    split <;> apply Strong.room <;> rw [depth,satDepth,satDepth] <;> decide
  have use := (t.inlineProof (extra E (b.left p))).inlineProof (b.right p)
  have z := (DecoderArithmetic.Values.zero (lookupBase.map e).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (z.exE (p:=P) (q:=Q) use (of_decide_eq_true rfl) sq) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
