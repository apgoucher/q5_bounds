import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterReady
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSelect
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRegisters
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees

/-! # Exporting the result of a successful pattern match

Start with a proposed refutation of the row conclusion. The scanner
makes the selected pattern available. Opening its four witnesses
and its equality supplies the premises of the local deduction.
Its conclusion contradicts the transported refutation at that same
extension, so the row can close all the search witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf get extra carry pad ap)
open Trail (Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Item1SchemaChallenge (sig)
open Recognize (site)
open private Line.rename_num Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n j : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
    {q : HF.Formula 10}

variable {ps : List (HF.Formula 5)}

def PatternCase (ps : List (HF.Formula 5)) (q : HF.Formula 10) (u : Pattern) (j : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 → ∀ {B : SortContext sig} {m : Nat}
      (s : Stage B m) (v : Fin m → Fin n) (x y z w b r : Fin n),
    AddSeed.Pf Γ (number x) 0 → AddSeed.Pf Γ (number y) 0 →
    AddSeed.Pf Γ (number z) 0 → AddSeed.Pf Γ (number w) 0 →
    Pf Γ (.eq r (f 10)) 0 →
    Pf Γ (patternGraph s v u x y z w b r) 0 →
    depth (patternGraph s v u x y z w b r) ≤ 2^245 →
    Pf Γ (rename (f ∘ Children.up 7) q) (2^236)

theorem PatternCase.opened {u : Pattern} (body : PatternCase ps q u j)
    (hf : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester MatrixEval.RejectPath.Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) j) 0)
    (deny : Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0)
    {L Z l D M c : Fin n}
    (a : Pf Γ (stage.view (slots f L Z l D M c) u.accept) (2^232))
    (size : depth (stage.view (slots f L Z l D M c) u.accept) ≤ 2^245) :
    Pf Γ .bot (2^237) := by
  let p := stage.view (slots f L Z l D M c) u.accept
  have add := Force.addContext Γ p
  have t : Pf (p :: Γ) .bot (2^236+1+2^231) := by
    refine openPattern (s:=stage) (f:=slots f L Z l D M c) (p:=u)
      (lookupBase.map (Force.comp hf add)) (read10 f L Z l D M c)
      (get List.mem_cons_self) size ?_
    intro n' Δ g e x y z w b r nx ny nz nw eq right sm
    have i := Force.comp add e
    have num := carry i tag
    rw [Line.rename_num] at num
    have res := body (f:=g ∘ f) (Force.comp hf i) (paid.map i) (test.map i) num stage (g ∘ slots f L Z l D M c)
      x y z w b r nx ny nz nw eq right sm
    have h := carry i deny
    rw [rename,rename,Line.rename_comp] at h
    exact ap h res
  exact pad (t.inlineProof a) (by decide)

private theorem PatternCase.run (body : PatternCase ps q (Pattern.logical j) j)
    (hf : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (hj : j < 27)
    (tag : Pf Γ (numeralF (f 5) j) 0)
    (deny : Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0) :
    Case Γ f (2^237) := by
  intro m Δ g e L Z l D M c _ _ _ selected _ sm _
  have i := Force.comp hf e
  have A := lookupBase.map i
  have C := Gate.baseContext A (decoderGround.map i)
  have t := carry e tag
  rw [Line.rename_num] at t
  have h := carry e deny
  rw [rename,rename,Line.rename_comp] at h
  obtain ⟨a,r⟩ := select (s:=stage) (f:=slots (g ∘ f) L Z l D M c)
    A C (read7 (g ∘ f) L Z l D M c) hj t selected sm
  exact PatternCase.opened body (f:=g ∘ f) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c) i (paid.map e) (test.map e) t h a r

theorem closePattern (sm : depth q ≤ 2000) {j : Nat}
    (refute : ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
      Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 →
      Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0 → Pf Γ .bot (2^242)) :
    Pf (numeralF 5 j :: tableOf (laws ps)) (Recognize.move q) (2^243) := by
  let T := numeralF (5 : Fin 17) j
  let B := (Recognize.move q).imp .bot
  let R := Order.closed 17 NumberSetup.seed
  let Δ := R :: T :: tableOf (laws ps)
  have i : Force.extend id seeded Δ := by
    intro p hp
    rw [renameId]
    rcases List.mem_cons.mp hp with rfl|h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (retains _ h))
  have g : Force.extend id seeded (B :: Δ) := Force.comp i (Force.addContext Δ B)
  have t : Pf (B :: Δ) T 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have paid : Paid (B :: Δ) ps :=
    ⟨.tail _ (.tail _ (.tail _ (paidAt ps).adjoin)),
      fun p h => .tail _ (.tail _ (.tail _ ((paidAt ps).tests p h)))⟩
  have no := TestLaw.withInstance g (by
    intro Θ ex test
    exact refute (Force.comp g ex) (paid.map ex) test
      (t.weaken (fun p h => by rw [← renameId p]; exact ex p h))
      (get (Γ:=B :: Δ) (p:=B) (d:=0) List.mem_cons_self |>.weaken
        (fun p h => by rw [← renameId p]; exact ex p h)))
  have yes : Pf Δ (Recognize.move q) (2^242+3000) := by
    apply no.impI.classical.enlarge _ (by decide)
    simp only [B,Recognize.move,price,Strong.K,depth,depth_rename]
    omega
  have seed := Input.seedFromBook (f:=Atomic.five (site 1) (site 2)
    (site 3) (site 4) (site 5)) (atRow (rowOf (laws ps))).valid
  exact pad (yes.inlineProof (extra T seed)) (by decide)

theorem fromPattern (scan : Shared) {q : HF.Formula 10} (sm : depth q ≤ 2000)
    {j : Nat} (hj : j < 27) (body : PatternCase ps q (Pattern.logical j) j) :
    Pf (numeralF 5 j :: tableOf (laws ps)) (Recognize.move q) (2^243) := by
  refine closePattern sm ?_
  intro n Γ f e payment test tag no
  exact eliminate scan e hj tag (PatternCase.run body e payment test hj tag no)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
