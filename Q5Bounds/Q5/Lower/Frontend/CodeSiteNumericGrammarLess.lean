import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessBound
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarEqual
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitLess
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityResolved
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignShift
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericParseComparison

/-! # The less-than clause

Use one new stack for both children. They certify their answers at
displacement one and the order guard compares those same answers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest CanHit Assigned total signed emission output
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open Strong (fit)
variable {x' l S : Fin n}
private theorem dischargeInputs {P H L R : HF.Formula n}
    (holds : Pf Γ P (2^238+2^235+4)) (left : Pf Γ L 5) (right : Pf Γ R 5)
    (got : Pf (R::L::P::Γ) H (2^237+2^236))
    (sm : depth H ≤ 1140) (ps : depth P ≤ 801) :
    Pf Γ H (2^238+2^235+24) := by
  have answer := (got.inlineProof (extra L (extra P right))).inlineProof (extra P left)
  exact (holds.cut answer).enlarge (by simp only [K,price,depth];omega) (by decide)

theorem lessAnswered (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0) (push : Pf Γ (pairF z y l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (status : Bi Γ (sat (s 2) (s 3) b σ) (.mem u v) K (2^238+2^235))
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x l u) 5)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' l v) 5) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^235+100) := by
  refine pad (bySign (d:=2^238+2^235+24) ?_) (by decide)
  intro sgn Δ e sign bit
  have lift : ∀ t ∈ Γ, t ∈ Δ := by
    intro p h
    have q := e p h
    rw [renameId] at q
    exact q
  let R := CanHit (combined Rest.rest) 0 x' l v
  let L := CanHit (combined Rest.rest) 0 x l u
  let P := Row.Propositional.signed sgn (.mem u v)
  let H := CanHit (combined Rest.rest) 1 a y o
  have holds : Pf Δ P (2^238+2^235+4) :=
    compareStatus sgn (of_decide_eq_true rfl) (status.weaken lift) sign
  have j := Force.comp (Force.comp (Force.addContext Δ P) (Force.addContext _ L))
    (Force.addContext _ R)
  have f : Force.extend id Γ (R::L::P::Δ) := Force.comp e j
  have cc := code.map f
  have lt : Pf (R::L::P::Δ) L 0 := get (.tail _ List.mem_cons_self)
  have rt : Pf (R::L::P::Δ) R 0 := get List.mem_cons_self
  have sig : Pf (R::L::P::Δ) P 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have got : Pf (R::L::P::Δ) H (2^237+2^236) :=
    ltHit (u:=u) (w:=v) (x:=x) (x':=x') (a:=a) (y:=y) (b:=l) (z:=z) (o:=o)
      (B.map f) reg add sgn cc (mapLit f zero) (mapPair f push)
      (Row.MP.numMap f na) (Row.MP.numMap f ny) (Row.MP.numMap f no)
      (mapLit j bit) sig lt rt
  have sm : depth H ≤ 1140 := (canHitSize (Prefix.sizeGood.trans (by decide))
    (k:=1) (by decide) a y o).trans (by decide)
  have ps : depth P ≤ 801 := Row.Propositional.signedSize sgn (of_decide_eq_true rfl)
  exact dischargeInputs holds (left.weaken lift) (right.weaken lift) got sm ps

private theorem lessResolved (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (push : Pf Γ (pairF z y l) 0) (one : Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nl : Pf Γ (number l) 0) (ll : Pf Γ (.mem l (s 2)) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w l) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (t : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) 0)
    (t' : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x' v) 0)
    (c : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (c' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x' v) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^235+80000) := by
  have res := lessAt B add paid fixed fees live nN nu nv one one c c' code zero row
  have hitL := useTotal t ll nl asn
  have hitR := useTotal t' ll nl asn
  have ans := lessAnswered B reg add code zero push na ny no res hitL hitR
  exact pad ans (by decide)

theorem lessValues (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (push : Pf Γ (pairF z y l) 0) (one : Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nl : Pf Γ (number l) 0) (ll : Pf Γ (.mem l (s 2)) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w l) 0)
    (left : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (right : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x'.succ 0)) 5200) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^235+100000) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm := signedSize sg (s 2) (s 3) a b σ y o
  refine pad (withChild (H:=H) (U:=s 2) (T:=s 4) (D:=s 3)
    (d:=2^238+2^235+90000) sg left (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f e u lu nu leftU childU
  have z := carry e right
  rw [resultRename] at z
  refine withChild (H:=f H) (U:=f (s 2)) (T:=f (s 4)) (D:=f (s 3))
    (d:=2^238+2^235+80000) sg z (by rw [depth_rename];omega) ?_
  intro n' Θ g h v _ nv rightV childV
  let p := Force.comp e h
  have row' := carry p row
  have l₁ := carry p asn
  have t := carry h leftU
  have c := carry h childU
  rw [entryMap] at row'
  rw [assignedMap] at l₁
  rw [totalMap] at t
  rw [emissionMap] at c
  rw [signedMap,signedMap]
  have ans := lessResolved (B.map p) reg add paid (fixed.map p) fees (code.map p)
    (mapLit p zero) (mapPair p push) (mapLit p one) row' (carry p live)
    (Row.MP.numMap p nN) (Row.MP.numMap p na) (Row.MP.numMap p ny) (Row.MP.numMap p no)
    (Row.MP.numMap p nl) (carry p ll) l₁ (Row.MP.numMap h nu) nv t rightV c childV
  exact ans

private theorem dischargeStack {P Q : HF.Formula n} (sizeP : depth P ≤ 1180)
    (sizeQ : depth Q ≤ 1140) (given : Pf Γ P (2^237+112000))
    (body : Pf (P::Γ) Q (513 + (2^238+2^235+100000))) :
    Pf Γ Q (2^238+2^235+200000) :=
  (given.cut body).enlarge (by simp only [price,K,depth]; omega) (by decide)

theorem GrammarSite.lessRow (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (one : Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nz : Pf Γ (number z) 0) (nw : Pf Γ (number w) 0)
    (nx : Pf Γ (number x) 0) (nx' : Pf Γ (number x') 0)
    (left : Pf Γ (entryF 0 S N w x) 0) (right : Pf Γ (entryF 0 S N w x') 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z y) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^236) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have small := signedSize sg (s 2) (s 3) a b σ y o
  refine pad (withNumPair (d:=2^238+2^235+200000) site.book.basis
    (pad nz (by decide)) (pad ny (by decide)) (small.trans (by decide)) ?_) (by decide)
  intro Δ e nl push
  rw [signedMap]
  have q := site.map e
  let R := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ w.succ 0
  let V := HF.Formula.mem 0 (s 2).succ
  let Z := successor z.succ w.succ
  let i := Force.addContext Δ Z
  have old := carry e asn
  rw [assignedMap] at old
  have shifted : Pf Δ R (2^237+112000) := by
    have a₁ := assignedShift (q.book.map i) site.reg site.add (extra Z (mapLit e one))
      (w:=z.succ) (r:=w.succ) (get List.mem_cons_self) (extra Z push) (extra Z nl) (extra Z old)
    exact pad (a₁.inlineProof (succOfLit q.book.basis (mapLit e zero) (mapLit e one))) (by decide)
  let J := Force.comp (Force.addContext Δ R) (Force.addContext _ V)
  let h := Force.comp e J
  let p := site.map h
  have lrow := carry h left
  have rrow := carry h right
  have main := carry h row
  rw [entryMap] at lrow rrow main
  have lσ := carry h live
  have n₀ := Row.MP.numMap h nN
  have n₁ := Row.MP.numMap h nw
  have nr := Row.MP.numMap J nl
  have cert : Pf (V::R::Δ) R 0 := get (.tail _ List.mem_cons_self)
  have fst := childTerm sg p.book.ground p.law n₀ n₁ (Row.MP.numMap h nx) nr lrow lσ cert
  have snd := childTerm sg p.book.ground p.law n₀ n₁ (Row.MP.numMap h nx') nr rrow lσ cert
  have nA := Row.MP.numMap h na
  have nY := Row.MP.numMap h ny
  have nO := Row.MP.numMap h no
  have pp := mapPair J push
  have t := lessValues p.book p.reg p.add p.paid p.fixed fees (code.map h) (mapLit h zero)
    pp (mapLit h one) main lσ n₀ nA nY nO nr (get List.mem_cons_self) cert fst snd
  have val := t.inlineProof (extra R (Least.liveNum q.book.ground nl))
  have sR : depth R ≤ 1180 := assignedSize sg ..
  have sQ := signedSize sg (s 2).succ (s 3).succ a.succ b.succ σ.succ y.succ o.succ
  exact dischargeStack sR sQ shifted val

open MatrixEval (ltCode)
open Index.Grammar (TreeRule)

theorem GrammarSite.lessCase (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.lit 1) (.var 17)
      (.seen 0 (.var 15) (.lit 1) (.var 18)
        (.hit 1 (.var 15) (.lit 0) (ltCode (.var 17) (.var 18))))).Valid Γ S η := by
  intro N w x en ew ex hx M v y em ev ey hy P z a ep ez ea
  cases en; cases em; cases ep with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  cases ew with | lit _ wn one =>
  cases ev with | lit _ _ one' =>
  have adj := termLiteral site.book.basis (by decide) (raise0 one') (raise0 one) hy
  let R := entryF 0 S (η 15) w (η 18)
  let j := Force.addContext Γ R
  have t := site.map j
  have sg := combinedSize (Rest.small.trans (by decide))
  suffices h : Pf (R::Γ) (entryF 1 S (η 15) z a) (Work+30000) from
    pad (h.inlineProof adj) (by decide)
  refine writeFormula sg t.book.basis t.dom t.law (DecoderArithmetic.Values.num j nn)
    (ez.map j).numeric (ea.map j).numeric ?_
  intro m Δ f i b σ r o live row nN nz zero na _ nr no assigned
  let e := Force.comp j i
  refine pad (withLessCode (site.book.map e).basis (ea.map e) (d:=2^238+2^236) ?_) (by decide)
  intro Θ p x y xx yy src
  cases xx; cases yy
  have g := Force.comp e p
  have l := carry g hx
  have rr := carry (Force.comp i p) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
  unfold R at rr
  rw [entryMap] at l rr
  have mrow := carry p row
  have asn := carry p assigned
  rw [entryMap] at mrow
  rw [assignedMap] at asn
  have live' := carry p live
  have nN' := Row.MP.numMap p nN
  have na' := Row.MP.numMap p na
  have nr' := Row.MP.numMap p nr
  have no' := Row.MP.numMap p no
  have nz' := Row.MP.numMap p nz
  have zero' := mapLit p zero
  exact (site.map g).lessRow fees src zero' (mapLit g (raise0 one)) mrow
    live' nN' na' nr' no' nz'
    (Row.MP.numMap g (raise0 wn)) (Row.MP.numMap g (raise0 xn))
    (Row.MP.numMap g (raise0 yn)) l rr asn

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
