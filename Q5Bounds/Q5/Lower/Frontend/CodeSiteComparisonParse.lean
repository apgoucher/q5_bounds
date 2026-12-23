import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonShell
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRootSlots
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro

/-! # The selected root gives the actual sentence and its body

The child parse may arrive with different numerical representatives.
Two uses of pairing injectivity identify its header and both components
of that header. A final substitution on the outermost pair retargets
the parse to the conclusion whose truth the decoder supplied.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open MatrixEval.RejectPath (Pattern)
open Row.Rejection.Probe
open Row.Rejection.Gate (baseContext)
open Row.MP.Tag (cancel)
open Row.MP.Tag.Shell (injective)
open private Row.MP.Tag.changeOutput
  from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.payload
  from Q5Bounds.Q5.Lower.RejectRoot
namespace Root
variable {Y W e p z u : Fin n} {t : Pattern} {k : Nat}

def Open (Γ : List (HF.Formula n)) (z a : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
  Force.extend g Γ Δ → ∀ b, Pf Δ (number b) 0 →
  AddSeed.Pf Δ (numeralF (g z) 0) 0 →
  Logic.Read Δ b b b b (shell .x) (g a) → Pf Δ .bot d

private theorem retarget {v : Pattern} (C : Base Γ) (hz : Pf Γ (numeralF z 0) (2^226))
    (nb : Pf Γ (number b) 0) (h : Logic.Read Γ b b b b (.node t v) e)
    (eq : Pf Γ (.eq e a) (2^225)) (go : ∀ {m : Nat} {Δ : List (HF.Formula m)}
      {g : Fin n → Fin m}, Force.extend g Γ Δ → Pf Δ (number (g b)) 0 →
      AddSeed.Pf Δ (numeralF (g z) 0) 0 → Logic.Read Δ (g b) (g b) (g b) (g b)
        (.node t v) (g a) → Pf Δ .bot d) : Pf Γ .bot (d+2^228) := by
  cases h with
  | @pair l r _ _ _ nl nr p hl hr =>
    let N := numeralF z 0
    let P := pairF l r a
    have j := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) P)
    have q := go (g:=id) j (Row.MP.numMap j nb) (AddSeed.get (.tail _ List.mem_cons_self))
      (.pair (Row.MP.numMap j nl) (Row.MP.numMap j nr) (get List.mem_cons_self) (hl.map j) (hr.map j))
    have moved := Row.Rejection.Probe.Calc.movePair C p
      (pad (Order.AtRank.refl (by decide) C.eq l) (by decide))
      (pad (Order.AtRank.refl (by decide) C.eq r) (by decide)) eq
    exact pad ((q.inlineProof (Strong.extra N moved)).inlineProof hz) (by omega)

theorem read (A : Base Γ) (C : Row.MP.Context Γ U)
    (pairs : Pf Γ (pairF r p v) 0) (pa : Pf Γ (pairF z a p) 0)
    (h : Logic.Read Γ X Y Z W (code k) v) (body : Open Γ z a d) :
    Pf Γ .bot (d+2^228) := by
  change Logic.Read Γ X Y Z W (.node (Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.payload k)
    (.node (.lit 0) (shell (part k)))) v at h
  cases h with
  | pair _ _ top _ right =>
    cases right with
    | pair _ na head tag tree =>
      cases tag with
      | lit num =>
        have eq := (cancel injective C top pairs).2
        have head' := Row.MP.Tag.changeOutput C eq (pad head (by decide))
        obtain ⟨iz,ia⟩ := cancel injective C head' pa
        have hz := Calc.moveNumeral A 0 (by decide) (pad num (by decide)) (pad iz (by decide))
        obtain ⟨b,nb,_,law⟩ := outer.expose na tree
        exact retarget A hz nb law (pad ia (by decide)) (fun e => body e _)

private theorem rightSmall (P Q : HF.Formula n) (t : Pf Γ (andF P Q) (2^234))
    (small : depth (andF P Q) ≤ 2^245) : depth Q ≤ 2^245 ∧ Pf Γ Q (2^234+24) := by
  have lim : price (andF P Q) ≤ Strong.K := by unfold price Strong.K; omega
  rw [GraphKit.depth_and] at small
  exact ⟨by omega, pad (t.right lim) (by decide)⟩

private theorem parseEnd {Q : HF.Formula n} (h : Pf Γ Q (2^234+24))
    (pass : Pf (Q :: Γ) .bot (d+2^228+2^240+64*11)) : Pf Γ .bot (d+2^241) :=
  pad (pass.inlineProof h) (by omega)

private theorem parseGeneric (A : Base Γ) (nv : Pf Γ (number v) 0)
    (pat : Nat → Pattern)
    (valid : ∀ j < 11, Logic.valid (pat j) = true ∧ Logic.compound (pat j) = true ∧
      Logic.cost (pat j) ≤ 8192)
    (pass : ∀ j < 11, Selector.Pass Γ (pat j) v (d+2^228))
    (testOK : Pf Γ (stage.view (slots X w L i r p u v)
        (.both (.neg (.eq (.var 7) (.lit 2))) (Pattern.select pat 11))) (2^234))
    (small : depth (stage.view (slots X w L i r p u v)
        (.both (.neg (.eq (.var 7) (.lit 2))) (Pattern.select pat 11))) ≤ 2^245) :
    Pf Γ .bot (d+2^241) := by
  let f := slots X w L i r p u v
  let q := stage.view f (Pattern.select pat 11)
  obtain ⟨sizeq,ok⟩ := rightSmall (stage.view f (.neg (.eq (.var 7) (.lit 2)))) q testOK small
  have ext := Force.addContext Γ q
  refine parseEnd ok ?_
  refine Selector.select (k:=11) (t:=stage) (f:=f) (A.map ext)
    ⟨.here,rfl,rfl⟩ (Strong.extra q nv) pat (get List.mem_cons_self) sizeq valid ?_
  intro j hj m Δ g e
  exact pass j hj (g:=g) (Force.comp ext e)

theorem parse (A : Base Γ) (C : Row.MP.Context Γ U)
    (pairs : Pf Γ (pairF r p v) 0) (pa : Pf Γ (pairF z a p) 0)
    (nv : Pf Γ (number v) 0)
    (testOK : Pf Γ (stage.view (slots X w L i r p u v) test) (2^234))
    (body : Open Γ z a d) : Pf Γ .bot (d+2^241) := by
  refine parseGeneric (X:=X) (w:=w) (L:=L) (i:=i) (r:=r) (p:=p) (u:=u)
    A nv (MatrixEval.RejectRoot.root ArithmeticPath.canonical)
    (fun j hj => size ⟨j,hj⟩) ?_ testOK (testDepth _)
  intro j hj m Δ g e X' Y' Z' W' pat
  refine read (k:=j) (A.map e) (C.map e) (Row.MP.Tag.mapPair e pairs)
    (Row.MP.Tag.mapPair e pa) pat ?_
  intro m₁ Λ b u
  exact body (g:=b ∘ g) (Force.comp e u)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
