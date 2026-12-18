import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSucc
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmetic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleChoose
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleAdvance
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSemantics
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests

/-! # Semantic comparison beneath the two fresh heads of a sum or product -/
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
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}

open Arithmetic (op)
theorem alignedTwo (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (arg' : Pf Γ (.mem b (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (target : Pf Γ (.eq (η 20) z) (2^229))
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Aligned Γ (s 2) (s 4) τ₂ η
      (three (.lit 1) (.lit 0) (MatrixEval.Table.plus (.var 20) (.lit 2)))
      (three a b y) (2^234+40000) := by
  intro m Δ f e i j h
  have o := carry e ord
  have t := carry e ord'
  rw [Order.renameOrdered] at o t
  have n := h.num.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have ix : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases ix with rfl | rfl | rfl
  · exact pad (previousHead (B.map e) add (carry e live) (carry e arg) o
      (carry e fresh) t (carry e last) n h.val) (by decide)
  · exact pad (headValue (B.map e) add (carry e fresh) (carry e arg') t
      (carry e last) n h.val) (by decide)
  · let Q := variableValue (f (s 2)) (f (s 4)) (f τ₂) j (f y)
    let L := Q.imp .bot
    let k := Force.addContext Δ L
    have bad : Pf (L::Δ) .bot (2^234+3500) := by
      refine pad (Index.Emit.Value.openBinary (d:=2^234+3001) (op:=.add) (α:=.var 20) (β:=.lit 2)
        (h.map k) ?_) (by decide)
      intro r Ω g i u c a' b' sum
      let p := Force.comp e (Force.comp k i)
      have l := carry p ord
      have u' := carry p ord'
      rw [Order.renameOrdered] at l u'
      have old := alignedTarget (η:=η) B.basis target v p 0 u a'
      have w := moveTwo (B.map p) add (carry p live) l (carry p fresh) u' (carry p last)
        (a'.num.enlarge (by decide) le_rfl) (Row.MP.numMap (Force.comp k i) n)
        (o:=c) b'.val sum old
      have no := carry i (get (Γ:=L::Δ) (p:=L) (d:=0) List.mem_cons_self)
      unfold L Q at no
      rw [rename,valueMap] at no
      exact ap no w
    change Pf Δ Q _
    exact bad.impI.classical.enlarge
      (by simp only [L,Q,K,price,depth,valueSize];decide) (by decide)

open private MatrixEval.RejectRoot.Numeric.Emit.double MatrixEval.RejectRoot.Numeric.Emit.sum
  MatrixEval.RejectRoot.Numeric.Emit.prod from Q5Bounds.Q5.Lower.RootMatch

def doubleBody (mul : Bool) := MatrixEval.RejectRoot.Numeric.Emit.conj (.var 18)
  (MatrixEval.RejectRoot.Numeric.Emit.conj (.var 19)
    (MatrixEval.RejectRoot.Numeric.Emit.pure (three (.lit 1) (.lit 0)
      (MatrixEval.Table.plus (.var 20) (.lit 2))) (op mul 0 1 2)))

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem timesCode : op true (0 : Fin 3) 1 2 = ArithmeticPath.canonical.mul := by
  have e : three (0 : Fin 3) 1 2 = id := by
    funext i
    have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases l with rfl | rfl | rfl <;> rfl
  change rename (three 0 1 2) ArithmeticPath.canonical.mul = _
  rw [e,renameId]

theorem doubleShape (mul : Bool) :
    Index.Emit.doubleCode mul =
      MatrixEval.RejectRoot.Numeric.Emit.ex (MatrixEval.RejectRoot.Numeric.Emit.ex (doubleBody mul)) := by
  cases mul
  · rfl
  · rw [doubleBody,timesCode]
    rfl

theorem bothBody (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (arg' : Pf Γ (.mem b (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z l) 0)
    (q : Index.Emit.DoubleFields Γ (s 2) H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul) :
    Meaning Γ (s 2) (s 3) τ₂ η (doubleBody mul) (andF (.eq a u) (andF (.eq b v)
      (rel (op mul 0 1 2) (s 2) (three a b l)))) (2^236+8000) := by
  have h₁ := previousHead B add live arg ord fresh ord' last q.left.nw q.left.slotTag
  have h₂ := headValue B add fresh arg' ord' last q.right.nw q.right.slotTag
  have t₁ := twoTracks B add live arg ord fresh arg' ord' last nr tr q.left.tag q.left.sum
  have t₂ := twoTracks B add live arg ord fresh arg' ord' last nr tr q.right.tag q.right.sum
  have l := slotAnswer (η:=η) (k:=18) B left last q.left.nr q.left.nw q.nx q.left.nh
    q.left.key q.left.row t₁ h₁
  have m := slotAnswer (η:=η) (k:=19) B right last q.right.nr q.right.nw q.ny q.right.nh
    q.right.key q.right.row t₂ h₂
  exact meaningAnd B last l (meaningAnd B last m (readPure B add last (op mul 0 1 2)
    (alignedTwo (η:=η) B add live arg ord fresh arg' ord' last q.target val)))

def doubleTest (mul : Bool) (U u v l : Fin n) : HF.Formula (n+2) :=
  andF (.eq 1 u.succ.succ) (andF (.eq 0 v.succ.succ)
    (rel (op mul 0 1 2) U.succ.succ (three 1 0 l.succ.succ)))

theorem relOpSize (mul : Bool) (U u v y : Fin n) :
    depth (rel (op mul 0 1 2) U (three u v y)) ≤ 500 := by
  rw [Arithmetic.atThree]
  have h := Arithmetic.opSmall mul u v y
  exact (Arithmetic.relSize ..).trans (by omega)

theorem doubleTestSize (mul : Bool) (U u v l : Fin n) :
    depth (Least.refuteAll U (Least.refuteAll U.succ (doubleTest mul U u v l))) ≤ 1000 := by
  have h := relOpSize mul U.succ.succ 1 0 l.succ.succ
  simp only [Least.refuteAll,GuardRewrite.neg,doubleTest,depth_and,depth]
  omega

theorem doubleMeaning (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z l) 0)
    (q : Index.Emit.DoubleFields Γ (s 2) H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul) :
    Meaning Γ (s 2) (s 3) τ η (Index.Emit.doubleCode mul)
      (Least.refuteAll (s 2) (Least.refuteAll (s 2).succ (doubleTest mul (s 2) u v l)))
      (2^236+36000) := by
  rw [doubleShape]
  refine meaningSome (η:=η) (d:=2^236+22000) B live
    (Least.refuteAll (s 2).succ (doubleTest mul (s 2) u v l)) ?_
  intro m Δ f e a τ₁ arg ord fresh
  simp only [Least.refuteAll,GuardRewrite.neg,rename]
  refine meaningSome (η:=f ∘ η) (d:=2^236+8000) (B.map e) fresh
    (rename (Fin.cases 0 (Fin.succ ∘ Fin.cases a f)) (doubleTest mul (s 2) u v l)) ?_
  intro k Θ g j b τ₂ arg' ord' last
  have i := Force.comp e j
  have t := carry i tr
  have p := carry i left
  have h := carry i right
  have v' := carry i val
  have o := carry j ord
  rw [tracksMap] at t
  rw [emissionMap] at p h
  rw [valueMap] at v'
  rw [Order.renameOrdered] at o
  rw [Line.rename_comp,doubleTest,Line.rename_and,Line.rename_and,Tag.renameRel,SetArithmetic.three_map]
  exact bothBody (B.map i) add (carry i live) (carry j arg) o (carry j fresh)
    arg' ord' last (Row.MP.numMap i nr) t p h v' (q.map i)

/-! ## Closing the operation and its output -/
open Arithmetic (op opSmall)
open Least (refuteAll)
open Source.Forcing.Decoder (four)

theorem withHeads (B : Tag.Supplied Γ G s Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0) (ly : Pf Γ (.mem y (s 2)) 0)
    (suc : Pf Γ (op mul u v w) 0) :
    Bi Γ (refuteAll (s 2) (refuteAll (s 2).succ (doubleTest mul (s 2) u v y))) (.eq y w) K (2^236) := by
  have p := doubleChoose (y:=y) B.basis.eq (relOpSize mul (3 : Fin 4) 0 1 2) lu lv
  rw [marked,Tag.renameRel,Tag.renameRel,SetArithmetic.three_map,SetArithmetic.three_map] at p
  have t := Tag.bridge p (Arithmetic.absolute B fees mul lu lv ly)
    ((doubleTestSize mul (s 2) u v y).trans (by decide))
    ((relOpSize mul (s 2) u v y).trans (by decide)) ((opSmall mul u v y).trans (by decide))
  exact (Tag.bridge t (resultUnique B.basis suc y)
    ((doubleTestSize mul (s 2) u v y).trans (by decide))
    ((opSmall mul u v y).trans (by decide)) (by rw [depth];decide)).pad (by decide)

theorem doubleLaw (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0)
    (step : Pf Γ (op mul u v t) 0) (ly : Pf Γ (.mem l (s 2)) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z l) 0)
    (q : Index.Emit.DoubleFields Γ (s 2) H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul) :
    Bi Γ (sat (s 2) (s 3) p τ) (.eq l t) K (2^236+37000) := by
  have sm := doubleTestSize mul (s 2) u v l
  have sem := (doubleMeaning B add live nr tr left right val q).read (Force.sameContext Γ) q.out sm
  rw [renameId] at sem
  have link := satCong (D:=s 3) (U:=s 2) (σ:=τ) B.basis (pad q.eq (by decide))
  have m := Tag.bridge link.symm sem (by rw [satDepth];decide)
    (by rw [satDepth];decide) (sm.trans (by decide))
  exact (Tag.bridge m (withHeads B fees lu lv ly step)
    (by rw [satDepth];decide) (sm.trans (by decide)) (by rw [depth];decide)).pad (by decide)

variable {k' : Fin n}

theorem doubleAgreement (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (c : DoubleCode Γ mul x y l i o t a b k')
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0)
    (step : Pf Γ (Arithmetic.op mul u v W) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0) (nz : Pf Γ (number z) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h l p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z W) (2^237) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z W
  let P := L.imp .bot
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,satDepth,valueSize,depth]
    decide
  have e := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^236+2^232) := by
    refine pad (Index.Emit.double (d:=2^236+2^231) (B.basis.map e) (fixed.map e) mul
      (extra P c.zero) (extra P c.op) (extra P c.two)
      (extra P c.first) (extra P c.second) (extra P c.third) (extra P c.code)
      (extra P rz) (extra P row) ?_) (by decide)
    intro m Δ g ext η r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' fields
    have f := Force.comp e ext
    refine pad (withVariable (d:=2^236+38000) (B.map f) paid (carry f lt) (Row.MP.numMap f nz)
      (of_decide_eq_true rfl) ?_) (by decide)
    intro m' Ξ j i₁ Y ly val
    have i₂ := Force.comp f i₁
    have t := carry i₂ tr
    have q := carry i₂ left
    have q' := carry i₂ right
    have st := carry i₂ step
    rw [Arithmetic.opMap] at st
    rw [tracksMap] at t
    rw [emissionMap] at q q'
    have bi := doubleLaw (B.map i₂) add fees (carry i₂ lt)
      (Row.MP.numMap i₂ nr) t q q' (carry i₂ lu) (carry i₂ lv) st ly val (fields.map i₁)
    have k := Tag.bridge bi (eqValue (v:=(j (g W))) (B.map i₂) (carry i₂ lt) (pad val (by decide)))
      (by rw [satDepth];decide) (by rw [depth];decide) (by rw [valueSize];decide)
    have ok := Tag.fromBi k (by rw [satDepth];decide) (by rw [valueSize];decide)
    have no := carry (Force.comp ext i₁) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P L at no
    rw [rename,agreementMap] at no
    exact pad (ap no ok) (by decide)
  exact bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem doubleEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (c : DoubleCode Γ mul x y l i o t a b k')
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0)
    (step : Pf Γ (Arithmetic.op mul u v W) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w l W) (2^237+256) := by
  apply makeEmission
  intro m Δ f e τ r z p h lt nr nz _ _ rz row tr
  have h₀ := carry e left
  have h₁ := carry e right
  have k := carry e step
  rw [emissionMap] at h₀ h₁
  rw [Arithmetic.opMap] at k
  exact doubleAgreement (B.map e) add paid (fixed.map e) fees (c.map e)
    h₀ h₁ (carry e lu) (carry e lv) k lt nr nz rz row tr

open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
attribute [local irreducible] output emission total Least.someIn

theorem doubleOutput (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (code : DoubleCode Γ mul x y l z o t a b c) (nl : Pf Γ (number l) 0)
    (left : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (right : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ y.succ 0)) 5200) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ l.succ 0)) (2^238) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm : depth (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ l.succ 0)) ≤ 2000 := by
    rw [someDepth]
    exact (Nat.add_le_add_right (outputSize sg ..) 6).trans (by decide)
  refine pad (withChild (d:=2^237+30000) sg left sm ?_) (by decide)
  intro m Δ g e u lu nu totalU emitU
  have ry := carry e right
  rw [resultRename] at ry
  refine pad (withChild (d:=2^237+18000) sg ry (by rwa [depth_rename]) ?_) (by decide)
  intro k Θ f i v lv nv totalV emitV
  refine pad (withDoubleAt (d:=2^237+12000) ((B.map e).map i).basis mul (Row.MP.numMap i nu) nv
    (by rwa [depth_rename,depth_rename]) ?_) (by decide)
  intro Ξ j nw step
  let t := Force.comp i j
  let k' := Force.comp e t
  let C := B.map k'
  have tu := carry t totalU
  have eu := carry t emitU
  have tv := carry j totalV
  have ev := carry j emitV
  rw [totalMap] at tu tv
  rw [emissionMap] at eu ev
  have totalW := doubleTotal C reg add (code.map k') (Row.MP.numMap k' nl)
    (Row.MP.numMap t nu) (Row.MP.numMap j nv) nw step tu tv
  have emitW := doubleEmission C add paid (fixed.map k') fees (code.map k') eu ev
    (carry t lu) (carry j lv) step
  rw [resultRename,resultRename,resultRename]
  exact pad (makeOutput sg (Least.liveNum C.ground nw) nw totalW emitW) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

