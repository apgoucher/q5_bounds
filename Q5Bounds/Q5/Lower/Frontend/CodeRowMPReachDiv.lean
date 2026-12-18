import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRing

/-! # The numerical divisibility relation for the address product

Use the small relation on two numbers for the arithmetic steps.
The original compiled modulus remains available for the final witness.
-/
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

def address (a i : Fin n) := (Definable.addr 0).compile (two a a) i

theorem addressMap (f : Fin n → Fin m) (a i : Fin n) :
    rename f (address a i) = address (f a) (f i) := by
  rw [address,Children.renameTerm,SetArithmetic.two_map,address]

structure Mod (Γ : List (HF.Formula n)) (M i s z D : Fin n) : Prop where
  ni : Pf Γ (number i) 512
  first : Pf Γ (successor i s) 0
  product : Pf Γ (prodF M s z) 0
  last : Pf Γ (successor z D) 0

theorem Mod.map (a : Mod Γ M i s z D) (u : Force.extend f Γ Δ) :
    Mod Δ (f M) (f i) (f s) (f z) (f D) :=
  ⟨Values.num u a.ni, Values.succMap u a.first, Unpair.prodMap u a.product,
    Values.succMap u a.last⟩

def Div (D z : Fin n) := ex (andF (number 0) (prodF D.succ 0 z.succ))

theorem divSizeSmall (D z : Fin n) : depth (Div D z) ≤ 200 := by
  rw [Div,depth_ex,depth_and,AddAdvance.numDepth,Unpair.prodDepth]
  decide

theorem divRename (f : Fin n → Fin m) (D z : Fin n) :
    rename f (Div D z) = Div (f D) (f z) := by
  rw [Div,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_prod]
  rfl

theorem divIntro (nx : Pf Γ (number x) 512) (p : Pf Γ (prodF D x z) d) :
    Pf Γ (Div D z) (max 512 d+36) := by
  have k : Build Γ (Div D z) AddSeed.K (max 512 d+36) := by
    apply Build.one (d:=max 512 d+24) x
    rw [Line.rename_and,Line.rename_number,Line.rename_prod]
    exact (done nx).and (done p)
  exact k (fit ((divSizeSmall D z).trans (by decide)))

theorem divOpen (h : Pf Γ (Div D z) d) (size : depth q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (number x) 0 → Pf Δ (prodF (f D) x (f z)) 0 → Pf Δ (rename f q) e) :
    Pf Γ q (max d e+128) := by
  let A := number (0 : Fin (n+1))
  let P := prodF D.succ 0 z.succ
  let U := andF A P
  let j := bind Γ U
  let k := Force.comp (Force.addContext (U :: Γ.map (rename Fin.succ)) A) (Force.addContext _ P)
  have a : Pf (U :: Γ.map (rename Fin.succ)) U 0 := get List.mem_cons_self
  have sm : price U ≤ AddSeed.K := by
    simp only [price,U,A,P,depth_and,AddAdvance.numDepth,Unpair.prodDepth]; decide
  have b := body (Force.comp j k) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := (b.inlineProof (extra A (a.right sm))).inlineProof (a.left sm)
  exact pad (Deriv.exE (p:=U) (q:=q) h t (room ((divSizeSmall D z).trans (by decide)))
    (room (size.trans (by decide)))) (by omega)

theorem dist {p q : Fin n} (A : Base Γ) (s : Pf Γ (plus x y u) 48)
    (t : Pf Γ (prodF x i p) 48) (r : Pf Γ (prodF y i q) 48)
    (h : Pf Γ (prodF u i w) 48) : Pf Γ (plus p q w) (2^226) := by
  have a : Pf Γ (MulAdvance.product x i p) 48 := t
  have b := a.right (show price (MulAdvance.product x i p) ≤ AddSeed.K by
    rw [price,MulAdvance.productDepth]; decide)
  have ni : Pf Γ (number i) 512 := pad (b.left (by
    simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)) (by decide)
  let P := rename (fun _ => i) mpDist
  have d : Pf Γ P (2^225+24) :=
    (ring A ni).right (show price (ringAt i) ≤ AddSeed.K by rw [price,ringDepth]; decide)
  have v := Ring.distApply (i:=i) (pad (get (d:=0) (Γ:=P::Γ) List.mem_cons_self) (by decide))
    (extra P s) (extra P t) (extra P r) (extra P h)
  exact pad (v.inlineProof d) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
