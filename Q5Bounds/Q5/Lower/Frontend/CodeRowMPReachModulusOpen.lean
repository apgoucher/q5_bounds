import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulus
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase

/-! Open the compiled arithmetic graph of a modulus into numerical rows. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem useMod (addr : Pf Γ (address a i) 24) (first : Pf Γ (successor i s) 24)
    (prod : Pf Γ (prodF M s z) 3400) (last : Pf Γ (successor z D) 24)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (address a i) 0 → Mod Δ M i s z D → Pf Δ p d) :
    Pf Γ p (d+6000) := by
  let N := number i
  let X := address a i
  let F := successor i s
  let P := prodF M s z
  let L := successor z D
  let add := Force.comp (Force.addContext Γ X) (Force.comp (Force.addContext (X :: Γ) N)
    (Force.comp (Force.addContext (N :: X :: Γ) F)
      (Force.comp (Force.addContext (F :: N :: X :: Γ) P)
        (Force.addContext (P :: F :: N :: X :: Γ) L))))
  have t := body add (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨pad (get (d:=0) (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (by decide),
      get (.tail _ (.tail _ List.mem_cons_self)), get (.tail _ List.mem_cons_self),
      get List.mem_cons_self⟩
  have y := ((t.inlineProof (extra P (extra F (extra N (extra X last))))).inlineProof
    (extra F (extra N (extra X prod)))).inlineProof (extra N (extra X first))
  have ni := addressNumber (Γ:=X :: Γ) (a:=a) (i:=i) (get List.mem_cons_self)
  exact pad ((y.inlineProof ni).inlineProof addr) (by omega)

private def successorAddress (a s : Fin n) :=
  ex (andF (address a.succ 0) (successor 0 s.succ))

private def rowAt (a M z : Fin n) :=
  ex (ex (andF (.eq 1 M.succ.succ)
    (andF (successorAddress a.succ.succ 0) (prodF 1 0 z.succ.succ))))

private theorem modShape (a M D : Fin n) :
    modulus a M D = ex (andF (rowAt a.succ M.succ 0) (successor 0 D.succ)) := rfl

private theorem aSize (a i : Fin n) : depth (address a i) = 175 := by
  rw [addressEq]
  simp only [Grow.midEq, litEq, depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  rfl

local macro "modPrice" : tactic =>
  `(tactic| (simp only [price, rowAt, successorAddress, depth_ex, depth_and, depth,
    aSize, Unpair.prodDepth, AddAdvance.succDepth]; decide))

theorem openModulus {Q : HF.Formula n} (A : Base Γ) (mark : Pf Γ (modulus a M D) 0)
    (size : depth Q ≤ 1000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i s z, Pf Δ (address (f a) i) 0 →
      Mod Δ (f M) i s z (f D) → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+10000) := by
  rw [modShape] at mark
  refine pad (useSlot (p:=Q) (e:=d+8000) mark (by modPrice)
    (size.trans (by decide)) ?_) (by omega)
  intro Δ k hz
  have last := hz.right (by modPrice)
  have row := hz.left (by modPrice)
  refine pad (openTwo (T:=rename Fin.succ Q) (e:=d+7000) row (by modPrice)
    (by rw [depth_rename]; omega) ?_) (by omega)
  intro Θ j eq first pr
  rw [Line.rename_comp]
  have f := Force.comp k j
  have E := (A.map f).facts.data.basis.env
  have prod := rewriteMul (A.map f) (pad eq (by decide))
    (pad (E.refl 0) (by decide)) (pad (E.refl 2) (by decide)) pr
  refine pad (useSlot (e:=d+6000) first (by modPrice) (by rw [depth_rename]; omega) ?_) (by omega)
  intro Ω h r
  rw [Line.rename_comp]
  have g := Force.comp f h
  have final := Values.succMap (Force.comp j h) last
  have p := Unpair.prodMap h prod
  refine useMod (r.left (by modPrice)) (r.right (by modPrice)) p final ?_
  intro Φ o ha hm
  have b := body (Force.comp g o) 0 1 3 ha hm
  exact b

theorem smallDivides (a M v : Fin n) :
    depth (DecoderArithmetic.Path.divides a M v) ≤ 1000 := by
  simp only [DecoderArithmetic.Path.divides, DecoderArithmetic.Path.factor, shape, row, body,
    modShape, rowAt, successorAddress, depth_ex, depth_and, depth, aSize, Unpair.prodDepth,
    AddAdvance.numDepth, AddAdvance.succDepth]
  decide

/-- Rebuild the full divisibility test using the retained modulus and the new quotient. -/
theorem closeDiv (A : Base Γ) (h : Pf Γ (modulus a M D) 0)
    (r : Pf Γ (Div D v) (2^232+2^231+20000)) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^233) := by
  refine pad (divOpen (e:=2^227+160) r (smallDivides a M v) ?_) (by decide)
  intro m Δ f k x nx prod
  have t := carry k h
  rw [modulusMap] at t
  rw [divMap]
  exact finish (A.map k) t (pad nx (by decide)) (pad prod (by decide))

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure

