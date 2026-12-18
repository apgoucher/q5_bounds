import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBook
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtra

/-! # Substitution tables at the auxiliary scan
All four input registers start in the ambient natural-number bound.
The arithmetic zero in each address is the zero of the source span.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open Row.Rejection.Flag (Register)
open Source.Forcing.Arithmetic.Test (numeralF)
open Logic.Special.Counter (separateSum)
variable {x y : Fin n}

structure Scan (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (ρ : Fin 17 → Fin n) (N V L R z a b x y : Fin n) : Prop where
  book : Book Γ t f ρ N V L R
  ra : Register t f 16 a
  rb : Register t f 17 b
  rx : Register t f 18 x
  ry : Register t f 19 y
  na : AddSeed.Pf Γ (number a) 512
  nb : AddSeed.Pf Γ (number b) 512
  nx : AddSeed.Pf Γ (number x) 512
  ny : AddSeed.Pf Γ (number y) 512
  nz : AddSeed.Pf Γ (number z) 512
  zero : Pf Γ (empty z) 0
  less : Pf Γ (.mem z R) (2^231+2^225)

theorem Scan.map (w : Scan Γ t f ρ N V L R z a b x y) (e : Force.extend g Γ Δ) :
    Scan Δ t (g ∘ f) (g ∘ ρ) (g N) (g V) (g L) (g R) (g z) (g a) (g b) (g x) (g y) := by
  exact ⟨w.book.map e,w.ra.map g,w.rb.map g,w.rx.map g,w.ry.map g,
    DecoderArithmetic.Values.num e w.na, DecoderArithmetic.Values.num e w.nb,
    DecoderArithmetic.Values.num e w.nx, DecoderArithmetic.Values.num e w.ny,
    DecoderArithmetic.Values.num e w.nz,carry e w.zero,carry e w.less⟩

theorem Scan.zeroLit (w : Scan Γ t f ρ N V L R z a b x y) : Pf Γ (numeralF z 0) 0 := by
  rw [numeralF]; exact w.zero

theorem Scan.literal (w : Scan Γ t f ρ N V L R z a b x y) : Pf Γ (numeralF z 0) 24 :=
  pad w.zeroLit (by decide)

theorem Scan.empty (w : Scan Γ t f ρ N V L R z a b x y) :
    Field Γ t f R (.lit 0) z :=
  ⟨.lit w.nz (by decide) w.zeroLit.arithmetic,w.less,trivial⟩

theorem Book.guard (q : Book Γ t f ρ N V L R)
    (val : Tree Γ t.slots f t.reg α z 3) (safe : avoids 11 α)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem z R) (2^231) → Field Δ t f R α z → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (guardAt α p)) (d+2) := by
  let H := t.view f (.lt α (.var 14))
  let e := Force.addContext Γ H
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  have lt := Tree.readLess (t:=t) (f:=f) (q.base.map e) (val.map e) (q.radius.map e)
    (get List.mem_cons_self) (by change depth H ≤ _; omega)
  exact (body e lt ⟨val.map e,pad lt (by decide),safe⟩).imp size

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
