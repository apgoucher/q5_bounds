import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeakenData
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterTables

/-! # Reading the weakening comparison from the shared countertable criterion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

open Alignment (Countertables scanned scannedSize scannedMap)
open Recognize (site)

variable {z : Fin n}

abbrev target (g : Fin 21 → Fin n) (z : Fin n) :=
  scanned false true (g (loc (site 2))) (g (loc (site 4))) (g (loc (site 3)))
    (g 1) z (g (loc 10)) (g 0)

theorem Data.comparison (tables : Countertables) (t : Data Γ g c z) :
    Pf Γ (target g z) (2^238+2^237+2000) := by
  let N := (target g z).imp .bot
  have i := Force.addContext Γ N
  have w := t.map i
  have nc : Pf (N :: Γ) (number c) 512 := w.header.left.enlarge
    (show AddSeed.K ≤ Strong.K by decide) (by decide)
  have nx : Pf (N :: Γ) (number (g (loc 10))) 512 := w.header.right.enlarge
    (show AddSeed.K ≤ Strong.K by decide) (by decide)
  have ny : Pf (N :: Γ) (number (g 0)) 512 := w.parts.1.right.enlarge
    (show AddSeed.K ≤ Strong.K by decide) (by decide)
  have no : Pf (N :: Γ) N 0 := get List.mem_cons_self
  have u : Pf (N :: Γ) .bot (2^238+2^237) := by
    refine tables (f:=g ∘ loc) (head:=false) (a:=g 1) (r:=g 2)
      w.seed (fees.map w.ctx) w.tag w.nz w.zero nc nc nx ny w.step rfl (fun _ => rfl) no ?_
    intro m Δ k e s ns miss
    exact refute30 (w.map e) ns miss
  refine u.impI.classical.enlarge ?_ (by decide)
  have sm : depth (target g z) ≤ 1503 := scannedSize .. 
  simp only [price,Strong.K,N,depth]
  omega

theorem fromCountertables (tables : Countertables) : Rows := by
  intro Θ i _ _ test n Γ g j z nz ez
  have e : Force.extend g hypotheses Γ := Force.comp i j
  have t : Tester bad Γ (g ∘ loc) := test.map j
  have sm : depth (target g z) ≤ 2000 := (scannedSize ..).trans (by decide)
  refine pad (withArity (Q:=target g z) (d:=2^238+2^237+2^226) e t sm ?_) (by decide)
  intro m Δ k l c h step
  let T := numeralF (k (g (loc 5))) 30
  have u := Force.addContext Δ T
  have ext := Force.comp (Force.comp e l) u
  have v : Data (T::Δ) (k ∘ g) c (k z) :=
    ⟨ext,(t.map l).map u,get List.mem_cons_self,
      h.map u,extra T step,extra T (MP.numMap l nz),extra T (carry l ez)⟩
  have proof := v.comparison tables
  have tag : Pf Δ T (2^224) := MP.Tag.mapLit (f:=k ∘ g) (Force.comp e l) lineParts.2.2
  rw [target,scannedMap]
  exact pad (proof.inlineProof tag) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
