import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtomic

/-! # Emitting variables, zero and term requests -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}

/-! ## The three variable slots of a term emission

The projected source contains index j, while its key is the pair r,z.
Recover the three register equalities before opening the emitted code.
-/

section
open Source.Forcing.Arithmetic.Test (tagged)
open Row.MP.Tag (mapPair mapTag)
open SetArithmetic (three)

open private DecoderArithmetic.Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {p' h j' r' k' u v' i' t' : Fin n}

def graphVar := MatrixEval.bvar (E.var 16)
def keyVar := MatrixEval.bvar (E.var 20)
def sumVar := MatrixEval.Table.plus (.var 16) (.var 15)
def targetVar := MatrixEval.op 3 keyVar (MatrixEval.bvar sumVar)

theorem varRule : selected true [0] = .output graphVar targetVar := rfl

structure SlotsAt (Γ : List (HF.Formula n)) (η : Nat → Fin n) (j r z : Fin n) : Prop where
  index : Pf Γ (.eq (η 16) j) (2^229)
  shift : Pf Γ (.eq (η 15) r) (2^229)
  target : Pf Γ (.eq (η 20) z) (2^229)

theorem SlotsAt.map (s : SlotsAt Γ η j' r' z) (e : Force.extend g Γ Δ) :
    SlotsAt Δ (g ∘ η) (g j') (g r') (g z) :=
  ⟨carry e s.index,carry e s.shift,carry e s.target⟩

private theorem combine (A : Base Γ) (p : Pf Γ (.eq a b) 0) (q : Pf Γ (.eq b c) (2^228+2^225)) :
    Pf Γ (.eq a c) (2^229) :=
  pad (Order.AtRank.trans (by decide) A.eq p q) (by decide)

theorem recoverSlots (A : Base Γ) (src : Pf Γ (pairF a j' x) 0) (keys : Pf Γ (pairF r' z h) 0)
    (head : Value Γ U η (key true) b) (code : Value Γ U η graphVar c)
    (eq : Pf Γ (.eq b h) (2^228)) (ev : Pf Γ (.eq c x) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      SlotsAt Δ (g ∘ η) (g j') (g r') (g z) → Pf Δ .bot d) :
    Pf Γ .bot (d+792) := by
  refine Value.openBinary (op:=.pair) (α:=.var 15) (β:=.var 20) (d:=d+396) head ?_
  intro m Δ g e r v hr hv p
  have w := projectPair (A.map e) (carry e eq) p (mapPair e keys)
  have er := combine (A.map e) (a:=g (η 15)) hr.val w.1
  have ez := combine (A.map e) (a:=g (η 20)) hv.val w.2
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.var 16) (d:=d) (code.map e) ?_
  intro o Θ f u l y hl hy q
  let k := Force.comp e u
  have v := projectPair (A.map k) (carry k ev) q (mapPair k src)
  exact go k ⟨combine (A.map k) (a:=f (g (η 16))) hy.val v.2,carry u er,carry u ez⟩

private theorem argEq (A : Base Γ) (x : Pf Γ (.eq a b) 0) (y : Pf Γ (.eq a c) (2^229)) :
    Pf Γ (.eq b c) (2^229+8) :=
  (Order.AtRank.trans (by decide) A.eq (Order.AtRank.symm (by decide) A.eq x) y).enlarge
    le_rfl (by decide)

private theorem shiftSum (A : Base Γ) (eq : Pf Γ (.eq a j') (2^229+8))
    (er : Pf Γ (.eq b r') (2^229+8)) (p : Pf Γ (plus a b c) 0) :
    Pf Γ (plus j' r' c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (three a b c) (three j' r' c) (2^229+13) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    · exact ⟨pad er (by decide),Order.AtRank.symm (by decide) A.eq er⟩
    have t := Order.AtRank.refl (k:=K) (by decide) A.eq c
    exact ⟨pad t (by decide),pad t (by decide)⟩
  have t := Order.AtRank.congr A.eq (plus 0 1 2)
    (by rw [DecoderArithmetic.Unpair.plusDepth]; decide) _ _ u (by decide)
  rw [Line.rename_plus,Line.rename_plus,DecoderArithmetic.Unpair.plusDepth] at t
  exact pad (ap t p) (by decide)

theorem SlotsAt.readKey (s : SlotsAt Γ η j' r' z) (A : Base Γ)
    (code : Value Γ U η keyVar x)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      Pf Δ (tagged 0 (g x) (g z)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+500) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.var 20)
    (d:=max d (2^230)+100) code ?_) (by omega)
  intro o Δ g e t i tag arg p
  have R := A.map e
  have k := argEq (a:=g (η 20)) (b:=i) R arg.val (s.map e).target
  have pair := Probe.Calc.shiftPair (x:=t) (y:=i) (z:=g x) R p
    (Order.AtRank.refl (k:=K) (by decide) R.eq t) k
  let P := pairF t (g z) (g x)
  have i := Force.addContext Δ P
  have lab := Gate.taggedAt (k:=0) (t:=t) (x:=g z) (a:=g x) (by decide)
    (extra P tag.val) (get List.mem_cons_self)
  have q := go (Force.comp e (Force.comp i (Force.addContext (P::Δ) (tagged 0 (g x) (g z)))))
    (get List.mem_cons_self)
  apply (pair.cut (q.inlineProof lab)).enlarge _ (by omega)
  simp only [price,depth,K,DecoderArithmetic.Commutative.pairDepth];decide

theorem SlotsAt.readSum (s : SlotsAt Γ η j' r' z) (A : Base Γ)
    (code : Value Γ U η (MatrixEval.bvar sumVar) x)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ k, Pf Δ (number k) 0 → Pf Δ (plus (g j') (g r') k) 0 →
      Pf Δ (tagged 0 (g x) k) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+900) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=sumVar)
    (d:=max d (2^230)+500) code ?_) (by omega)
  intro o Δ g e t k lab v pair
  have bound := Gate.taggedAt (k:=0) (t:=t) (x:=k) (a:=g x) (by decide) lab.val pair
  refine pad (Value.openBinary (op:=.add) (α:=.var 16) (β:=.var 15)
    (d:=max d (2^230)+100) v ?_) (by omega)
  intro m Θ f i y w yl wr p
  let h := Force.comp e i
  have B := A.map h
  have a := argEq (a:=f (g (η 16))) (b:=y) B yl.val (s.map h).index
  have b := argEq (a:=f (g (η 15))) (b:=w) B wr.val (s.map h).shift
  have out := shiftSum (c:=f k) B a b p
  let P := plus (f (g j')) (f (g r')) (f k)
  let T := tagged 0 (f (g x)) (f k)
  let u := Force.comp (Force.addContext Θ P) (Force.addContext (P::Θ) T)
  have no := go (Force.comp h u) (f k) (extra T (extra P ((v.map i).num.enlarge (by decide) le_rfl)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (out.cut (no.inlineProof (extra P (mapTag i bound)))).enlarge _ (by omega)
  simp only [price,depth,K,DecoderArithmetic.Unpair.plusDepth];decide
end

/-! ## Inversion of the translation of a variable

For a variable at j, the two sides of the emitted equality query
the target at z and the shifted variable at j+r. This uses only the
observed row and the equations for its actual operands. -/

section
open Source.Forcing.Arithmetic.Test (tagged)
open Row.MP.Tag (mapPair mapTag)

variable {p' h j' r' k' u v' i' t' : Fin n}

private def Uses (Γ : List (HF.Formula n)) (j r z p : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ k b c t s, Pf Δ (number k) 0 → Pf Δ (plus (g j) (g r) k) 0 →
      Pf Δ (tagged 0 b (g z)) 0 → Pf Δ (tagged 0 c k) 0 → Pf Δ (numeralF t 3) 0 →
      Pf Δ (pairF t s (g p)) 0 → Pf Δ (pairF b c s) 0 → Pf Δ .bot d

private theorem Uses.map (u : Uses Γ j' r' z p' d) (e : Force.extend g Γ Δ) :
    Uses Δ (g j') (g r') (g z) (g p') d := fun i => u (Force.comp e i)

private theorem readTarget (A : Base Γ) (s : SlotsAt Γ η j' r' z)
    (out : Value Γ U η targetVar y) (eq : Pf Γ (.eq y p') (2^228))
    (go : Uses Γ j' r' z p' d) : Pf Γ .bot (max d (2^230)+2300) := by
  refine pad (Value.pairAt (α:=.lit 3) (β:=.bin .pair keyVar (MatrixEval.bvar sumVar))
    (d:=max d (2^230)+1900) out A eq ?_) (by omega)
  intro o Δ g e t a lab rest root
  refine pad (rest.openBinary (d:=max d (2^230)+1500) ?_) (by omega)
  intro m Θ f i b c l r mid
  let k := Force.comp e i
  refine pad ((s.map k).readKey (d:=max d (2^230)+900) (A.map k) l ?_) (by omega)
  intro u Λ g' j lb
  let k' := Force.comp k j
  refine (s.map k').readSum (d:=d) (A.map k') (r.map j) ?_
  intro u' Φ f' h w nw add rb
  let b' := Force.comp j h
  let c' := Force.comp i b'
  have left := mapTag h lb
  have main := mapPair c' root
  have both := mapPair b' (show Pf Θ (pairF b c (f a)) 0 from mid)
  exact go (Force.comp k' h) w (f' (g' b)) (f' (g' c)) (f' (g' (f t)))
    (f' (g' (f a))) nw add left rb (lab.map c').val main both

theorem variableRow (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (tx : Pf Γ (tagged 0 x j') 0) (rz : Pf Γ (pairF r' z h) 0)
    (row : Pf Γ (entryF 0 H h x p') 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ k b c t s, Pf Δ (number k) 0 → Pf Δ (plus (g j') (g r') k) 0 →
        Pf Δ (tagged 0 b (g z)) 0 → Pf Δ (tagged 0 c k) 0 → Pf Δ (numeralF t 3) 0 →
        Pf Δ (pairF t s (g p')) 0 → Pf Δ (pairF b c s) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : Uses Γ j' r' z p' d := go
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=max d (2^230)+38000) tx
    ((Row.MP.Tag.tagSize (k:=0) (by decide) x j').trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ e tag pr
  have row' := carry e row
  rw [entryMap] at row'
  refine pad (inversion (d:=max d (2^230)+3292) (A.map e) (fixed.map e) true
    (.node (by decide) tag pr (.done _)) (by decide) row' ?_) (by omega)
  intro m Θ f i j h' r w addr η _ br
  rw [varRule] at br
  let k := Force.comp e i
  refine reveal (d:=max d (2^230)+3092) (A.map k) addr br ?_
  intro o Λ g l _ _ y key src out eq u v
  let w := Force.comp k l
  have a := mapPair (Force.comp i l) pr
  have b := mapPair w rz
  refine recoverSlots (d:=max d (2^230)+2300) (A.map w) a b key src eq u ?_
  intro o' Φ g' t slots
  let h := Force.comp w t
  exact readTarget (A.map h) slots (out.map t) (carry t v) (main.map h)
end

/-! ## The empty-set formula emitted for the numeral zero -/

section
open Row.MP.Tag (mapPair mapLit mapTag)
variable {h j' r' k' u v' i' t' : Fin n}

open Source.Forcing.Arithmetic.Test (tagged)
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

def oldIndex := MatrixEval.Table.plus (.var 20) (.lit 1)
def memZero := E.bin .pair (.lit 2) (.bin .pair (MatrixEval.bvar (E.lit 0))
  (.bin .pair (MatrixEval.bvar oldIndex) (.lit 0)))
def zeroBody := MatrixEval.op 7 memZero lowCode
def zeroCode := E.bin .pair (.lit 9) zeroBody

theorem zeroTerm : selected true [2,0] = .output (MatrixEval.zero E) zeroCode := rfl

structure ZeroFields (Γ : List (HF.Formula n)) (z p ta body ti j mem bot i k z0 z' j1 bt bv : Fin n) : Prop where
  nta : Pf Γ (number ta) 0
  nbody : Pf Γ (number body) 0
  nti : Pf Γ (number ti) 0
  nj : Pf Γ (number j) 0
  nmem : Pf Γ (number mem) 0
  nbot : Pf Γ (number bot) 0
  ni : Pf Γ (number i) 0
  nk : Pf Γ (number k) 0
  nz0 : Pf Γ (number z0) 0
  nz' : Pf Γ (number z') 0
  nj1 : Pf Γ (number j1) 0
  nbt : Pf Γ (number bt) 0
  nbv : Pf Γ (number bv) 0
  allTag : Pf Γ (numeralF ta 9) 0
  allPair : Pf Γ (pairF ta body p) 0
  impTag : Pf Γ (numeralF ti 7) 0
  impPair : Pf Γ (pairF ti j body) 0
  parts : Pf Γ (pairF mem bot j) 0
  atom : Alignment.Atomic Γ 2 mem i k
  left : Pf Γ (tagged 0 i z0) 0
  zero : Pf Γ (numeralF z0 0) 0
  right : Pf Γ (tagged 0 k z') 0
  one : Pf Γ (numeralF j1 1) 0
  sum : Pf Γ (plus z j1 z') 0
  botTag : Pf Γ (numeralF bt 0) 0
  botValue : Pf Γ (numeralF bv 0) 0
  botPair : Pf Γ (pairF bt bv bot) 0

theorem ZeroFields.map {p ta body ti j mem bot i k z0 z' j1 bt bv : Fin n}
    (v : ZeroFields Γ z p ta body ti j mem bot i k z0 z' j1 bt bv) (e : Force.extend g Γ Δ) :
    ZeroFields Δ (g z) (g p) (g ta) (g body) (g ti) (g j) (g mem) (g bot) (g i) (g k) (g z0) (g z') (g j1) (g bt) (g bv) := by
  have out := carry e v.sum
  rw [Line.rename_plus] at out
  exact ⟨(num e (v.nta.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbody.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nti.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nj.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nmem.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbot.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.ni.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nk.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nz0.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nz'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nj1.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbt.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbv.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e v.allTag,mapPair e v.allPair,mapLit e v.impTag,mapPair e v.impPair,mapPair e v.parts,
    v.atom.map e,mapTag e v.left,mapLit e v.zero,mapTag e v.right,mapLit e v.one,
    out,mapLit e v.botTag,mapLit e v.botValue,mapPair e v.botPair⟩
end

/-! ## Reading both variable arguments of the membership atom -/

section
open Row.MP.Tag (mapPair)
variable {h j' r' k' u v' i' t' : Fin n}

open Source.Forcing.Arithmetic.Test (tagged)
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

open Row.MP.Tag (mapTag)
open private DecoderArithmetic.Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open SetArithmetic (three)

private theorem alignAdd (A : Base Γ) (eq : Pf Γ (.eq a z) (2^229+8)) (p : Pf Γ (plus a b c) 0) :
    Pf Γ (plus z b c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (three a b c) (three z b c) (2^229+13) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq b
      exact ⟨pad t (by decide),pad t (by decide)⟩
    have t := Order.AtRank.refl (k:=K) (by decide) A.eq c
    exact ⟨pad t (by decide),pad t (by decide)⟩
  have t := Order.AtRank.congr A.eq (plus 0 1 2)
    (by rw [DecoderArithmetic.Unpair.plusDepth]; decide) _ _ u (by decide)
  rw [Line.rename_plus,Line.rename_plus,DecoderArithmetic.Unpair.plusDepth] at t
  exact pad (ap t p) (by decide)

private theorem oldVar (A : Base Γ) (arg : Pf Γ (.eq (η 20) z) (2^229))
    (v : Value Γ U η (MatrixEval.bvar oldIndex) x)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ k b, Pf Δ (number k) 0 → Pf Δ (number b) 0 → Pf Δ (tagged 0 (g x) k) 0 →
        Pf Δ (numeralF b 1) 0 → Pf Δ (plus (g z) b k) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+900) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=oldIndex)
    (d:=max d (2^230)+500) v ?_) (by omega)
  intro o Δ g e t k lab w pair
  have bound := Gate.taggedAt (k:=0) (t:=t) (x:=k) (a:=g x) (by decide) lab.val pair
  refine pad (Value.openBinary (op:=.add) (α:=.var 20) (β:=.lit 1)
    (d:=max d (2^230)+100) w ?_) (by omega)
  intro m Θ f i y b l r p
  let h := Force.comp e i
  have B := A.map h
  have a := Order.AtRank.trans (by decide) B.eq
    (Order.AtRank.symm (x:=f (g (η 20))) (y:=y) (by decide) B.eq l.val) (carry h arg)
  have out := alignAdd (b:=b) (c:=f k) B (pad a (by decide)) p
  let P := plus (f (g z)) b (f k)
  let T := tagged 0 (f (g x)) (f k)
  let u := Force.comp (Force.addContext Θ P) (Force.addContext (P::Θ) T)
  have no := go (Force.comp h u) (f k) b
    ((w.map (Force.comp i u)).num.enlarge (by decide) le_rfl)
    ((r.map u).num.enlarge (by decide) le_rfl) (get List.mem_cons_self) (r.map u).val
    (get (.tail _ List.mem_cons_self))
  apply (out.cut (no.inlineProof (extra P (mapTag i bound)))).enlarge _ (by omega)
  simp only [price,depth,K,DecoderArithmetic.Unpair.plusDepth];decide

structure MemFields (Γ : List (HF.Formula n)) (z mem i k z0 z' j1 : Fin n) : Prop where
  ni : Pf Γ (number i) 0
  nk : Pf Γ (number k) 0
  nz0 : Pf Γ (number z0) 0
  nz' : Pf Γ (number z') 0
  nj1 : Pf Γ (number j1) 0
  atom : Alignment.Atomic Γ 2 mem i k
  left : Pf Γ (tagged 0 i z0) 0
  zero : Pf Γ (numeralF z0 0) 0
  right : Pf Γ (tagged 0 k z') 0
  one : Pf Γ (numeralF j1 1) 0
  sum : Pf Γ (plus z j1 z') 0

theorem readMem (A : Base Γ) (arg : Pf Γ (.eq (η 20) z) (2^229))
    (v : Value Γ U η memZero mem)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i k z0 z' j1, MemFields Δ (g z) (g mem) i k z0 z' j1 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+2600) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 2) (β:=.bin .pair (MatrixEval.bvar (.lit 0))
    (.bin .pair (MatrixEval.bvar oldIndex) (.lit 0))) (d:=max d (2^230)+2200) v ?_) (by omega)
  intro m Δ f e p q lab w outer
  refine pad (w.openBinary (d:=max d (2^230)+1800) ?_) (by omega)
  intro o Θ g j i u l r mid
  refine pad (r.openBinary (d:=max d (2^230)+1400) ?_) (by omega)
  intro o' Λ k t a b right nil inner
  have jt := Force.comp j t
  have ejt := Force.comp e jt
  have out := mapPair jt (show Pf Δ (pairF p q (f mem)) 0 from outer)
  have atom : Alignment.Atomic Λ 2 (k (g (f mem))) (k i) a :=
    ⟨(v.map ejt).num.enlarge (by decide) (by decide),(l.map t).num.enlarge (by decide) (by decide),
      right.num.enlarge (by decide) (by decide),k (g p),k (g q),k u,
      (lab.map jt).val,out,mapPair t mid,⟨b,nil.val,inner⟩⟩
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0)
    (d:=max d (2^230)+1000) (l.map t) ?_) (by omega)
  intro o'' Ξ q j' lz z0 lab0 val0 p
  have left := Gate.taggedAt (k:=0) (t:=lz) (x:=z0) (a:=q (k i)) (by decide) lab0.val p
  let full := Force.comp ejt j'
  refine pad (oldVar (η:=q ∘ k ∘ g ∘ f ∘ η) (z:=q (k (g (f z)))) (d:=d+36) (A.map full) (carry full arg) (right.map j') ?_) (by omega)
  intro m' Ψ b' e z' j1 nz' nj1 rb one sum
  let e' := Force.addContext Ψ (tagged 0 (b' (q (k i))) (b' z0))
  let z := Force.comp e e'
  let tail := Force.comp j' z
  have got := go (Force.comp ejt tail) (b' (q (k i))) (b' (q a)) (b' z0) z' j1
    ⟨(l.map (Force.comp t tail)).num.enlarge (by decide) le_rfl,
      (right.map tail).num.enlarge (by decide) le_rfl,
      (val0.map z).num.enlarge (by decide) le_rfl,
      extra _ nz',extra _ nj1,atom.map tail,get List.mem_cons_self,
      (val0.map z).val,extra _ rb,extra _ one,extra _ sum⟩
  exact pad (got.inlineProof (mapTag e left)) (by omega)
end

/-! ## Inversion of the emitted arithmetic zero graph -/

section
open Row.MP.Tag (mapPair)
variable {h j' r' k' u v' i' t' : Fin n}

variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

def ZeroUse (Γ : List (HF.Formula n)) (z b : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ ta body ti j mem bot i k z0 z' j1 bt bv, ZeroFields Δ (g z) (g b) ta body ti j mem bot i k z0 z' j1 bt bv → Pf Δ .bot d

theorem ZeroUse.map (u : ZeroUse Γ z b d) (e : Force.extend g Γ Δ) :
    ZeroUse Δ (g z) (g b) d := by
  intro m Θ f j
  have h := u (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

private theorem bodyRead (A : Base Γ) (eq : Pf Γ (.eq (η 20) z) (2^229))
    (v : Value Γ U η zeroCode a) (ab : Pf Γ (.eq a b) (2^228))
    (use : ZeroUse Γ z b d) : Pf Γ .bot (max d (2^230)+4200) := by
  refine pad (Value.pairAt (d:=max d (2^230)+3800) (α:=.lit 9) (β:=zeroBody) v A ab ?_) (by omega)
  intro m Δ g e ta body ha hb allP
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 7) (β:=.bin .pair memZero lowCode)
    (d:=max d (2^230)+3400) hb ?_) (by omega)
  intro o Θ f i ti j hi hj impP
  refine pad (hj.openBinary (d:=max d (2^230)+3000) ?_) (by omega)
  intro o' Λ k l mem bot hm hbot mid
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0)
    (d:=max d (2^230)+2600) hbot ?_) (by omega)

  intro o'' Ξ r u bt bv ht hv last
  let m := Force.comp e (Force.comp i (Force.comp l u))
  refine readMem (η:=r ∘ k ∘ f ∘ g ∘ η) (z:=r (k (f (g z)))) (d:=d) (A.map m) (carry m eq) (hm.map u) ?_
  intro n' Ψ a h x y z0 z' j1 t
  let e₃ := Force.comp u h
  let e₂ := Force.comp l e₃
  let e₁ := Force.comp i e₂
  have p1 := mapPair e₁ allP
  have p2 := mapPair e₂ (show Pf Θ (pairF ti j (f body)) 0 from impP)
  have p3 := mapPair e₃ (show Pf Λ (pairF mem bot (k j)) 0 from mid)
  have p4 := mapPair h (show Pf Ξ (pairF bt bv (r bot)) 0 from last)
  exact use (Force.comp e e₁) (a (r (k (f ta)))) (a (r (k (f body)))) (a (r (k ti)))
    (a (r (k j))) (a (r mem)) (a (r bot)) x y z0 z' j1 (a bt) (a bv)
    ⟨(ha.map e₁).num.enlarge (by decide) le_rfl,(hb.map e₁).num.enlarge (by decide) le_rfl,
     (hi.map e₂).num.enlarge (by decide) le_rfl,(hj.map e₂).num.enlarge (by decide) le_rfl,
     (hm.map e₃).num.enlarge (by decide) le_rfl,(hbot.map e₃).num.enlarge (by decide) le_rfl,
     t.ni,t.nk,t.nz0,t.nz',t.nj1,(ht.map h).num.enlarge (by decide) le_rfl,
     (hv.map h).num.enlarge (by decide) le_rfl,(ha.map e₁).val,p1,(hi.map e₂).val,p2,p3,
     t.atom,t.left,t.zero,t.right,t.one,t.sum,(ht.map h).val,(hv.map h).val,p4⟩

theorem zero {p : Fin n} (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (two : Pf Γ (numeralF t' 2) 0) (zero : Pf Γ (numeralF y 0) 0)
    (pr : Pf Γ (pairF t' y x) 0) (q : Pf Γ (pairF y y y) 0)
    (rz : Pf Γ (pairF r' z h) 0) (row : Pf Γ (entryF 0 H h x p) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ ta body ti j mem bot i k z0 z' j1 bt bv, ZeroFields Δ (g z) (g p) ta body ti j mem bot i k z0 z' j1 bt bv → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : ZeroUse Γ z p d := go
  refine pad (inversion (d:=max d (2^230)+4796) A fixed true
    (.node (by decide) two pr (.node (by decide) zero q (.done _))) (by decide) row ?_) (by omega)
  intro m Δ f e i p' r v addr η _ br
  rw [zeroTerm] at br
  refine reveal (d:=max d (2^230)+4596) (A.map e) addr br ?_
  intro o Θ g j _ _ _ key _ out eq _ vv
  refine Value.openBinary (op:=.pair) (α:=.var 15) (β:=.var 20) (d:=max d (2^230)+4200) key ?_
  intro o' Λ k l t x' _ atx pair
  let w := Force.comp j l
  let y := Force.comp e w
  have src := mapPair y rz
  have z' := projectPair (A.map y) (carry l eq) pair src
  have a' := Order.AtRank.trans (x:=k (g (η 20))) (y:=x') (by decide) (A.map y).eq atx.val z'.2
  exact bodyRead (η:=k ∘ g ∘ η) (A.map y) (pad a' (by decide)) (out.map l) (carry l vv) (main.map y)
end

/-! ## Inversion of the successor request and its bound target -/

section
open Row.MP.Tag (mapPair mapLit)
variable {h j' r' k' u v' i' t' : Fin n}

open private MatrixEval.RejectRoot.Numeric.Emit.unary from Q5Bounds.Q5.Lower.RootMatch
open MatrixEval.RejectRoot.Numeric
variable {p' w o' h' i₀ : Fin n}

def succCode := MatrixEval.RejectRoot.Numeric.Emit.unary ArithmeticPath.canonical (.var 20) (.var 18)

def childKey (shift slot : Nat) : E :=
  .bin .pair (.bin .add (.var 15) (.lit shift)) (.lit slot)

theorem succRule : selected true [2,1] = .demand 0 (childKey 1 0) (.var 16) (.var 18)
    (.output (MatrixEval.succ (E.var 16)) succCode) := rfl

structure SuccFields (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n)
    (r x z p r' w o h p' : Fin n) : Prop where
  nr : Pf Γ (number r') 0
  nw : Pf Γ (number w) 0
  no' : Pf Γ (number o) 0
  nh : Pf Γ (number h) 0
  child : Pf Γ (number (η 18)) 0
  one : Pf Γ (numeralF o 1) 0
  zero : Pf Γ (numeralF w 0) 0
  sum : Pf Γ (plus r o r') 0
  key : Pf Γ (pairF r' w h) 0
  row : Pf Γ (entryF 0 H h x (η 18)) 0
  target : Pf Γ (.eq (η 20) z) (2^229)
  out : Value Γ U η succCode p'
  eq : Pf Γ (.eq p' p) (2^228)

theorem SuccFields.map {r p : Fin n} (h : SuccFields Γ U H η r x z p r' w o' h' p')
    (e : Force.extend g Γ Δ) :
    SuccFields Δ (g U) (g H) (g ∘ η) (g r) (g x) (g z) (g p) (g r') (g w) (g o') (g h') (g p') := by
  have sum := carry e h.sum
  have row := carry e h.row
  rw [Line.rename_plus] at sum
  rw [entryMap] at row
  exact ⟨(num e (h.nr.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.nw.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.no'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.nh.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.child.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e h.one,mapLit e h.zero,sum,mapPair e h.key,row,carry e h.target,h.out.map e,carry e h.eq⟩

def SuccUse (Γ : List (HF.Formula n)) (U H r x z p : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ η r' w o' h' p', SuccFields Δ (g U) (g H) η (g r) (g x) (g z) (g p) r' w o' h' p' →
    Pf Δ .bot d

theorem SuccUse.map {r p : Fin n} (t : SuccUse Γ U H r x z p d) (e : Force.extend g Γ Δ) :
    SuccUse Δ (g U) (g H) (g r) (g x) (g z) (g p) d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h
end

/-! ## Reading a child request at the increased number of binders -/

section
open Row.MP.Tag (mapPair mapLit)
open Root.Proof (entrySize)
variable {h j' r' k' u v' i' t' : Fin n}

variable {p' w o' h' i₀ : Fin n}

open private DecoderArithmetic.Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
private theorem shiftEntryZero (A : Base Γ) (row : Pf Γ (entryF 0 H x y z) 0)
    (ha : Pf Γ (.eq x a) (2^229+20)) (hb : Pf Γ (.eq y b) (2^229+20))
    (hc : Pf Γ (.eq z c) (2^229+20)) : Pf Γ (entryF 0 H a b c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (Source.Forcing.Decoder.four H x y z)
      (Source.Forcing.Decoder.four H a b c) (2^229+25) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq H
      exact ⟨pad t (by decide),pad t (by decide)⟩
    · exact ⟨pad ha (by decide),Order.AtRank.symm (by decide) A.eq ha⟩
    · exact ⟨pad hb (by decide),Order.AtRank.symm (by decide) A.eq hb⟩
    exact ⟨pad hc (by decide),Order.AtRank.symm (by decide) A.eq hc⟩
  have s := entrySize (k:=0) (by decide) (0 : Fin 4) 1 2 3
  have t := Order.AtRank.congr A.eq (entryF 0 0 1 2 3)
    (by unfold K;omega) _ _ u (by decide)
  rw [entryMap,entryMap] at t
  exact pad (ap t row) (by omega)

structure ChildFields (Γ : List (HF.Formula n)) (H r x y r' w o h : Fin n)
    (shift slot : Nat) : Prop where
  nr : Pf Γ (number r') 0
  nw : Pf Γ (number w) 0
  no' : Pf Γ (number o) 0
  nh : Pf Γ (number h) 0
  tag : Pf Γ (numeralF o shift) 0
  slotTag : Pf Γ (numeralF w slot) 0
  sum : Pf Γ (plus r o r') 0
  key : Pf Γ (pairF r' w h) 0
  row : Pf Γ (entryF 0 H h x y) 0

variable {shift slot : Nat}
theorem ChildFields.map {r : Fin n} (s : ChildFields Γ H r x y r' w o' h' shift slot)
    (e : Force.extend g Γ Δ) :
    ChildFields Δ (g H) (g r) (g x) (g y) (g r') (g w) (g o') (g h') shift slot := by
  have sum := carry e s.sum
  have row := carry e s.row
  rw [Line.rename_plus] at sum
  rw [entryMap] at row
  exact ⟨(num e (s.nr.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nw.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.no'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nh.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e s.tag,mapLit e s.slotTag,sum,mapPair e s.key,row⟩

def TermDemand (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n)
    (shift slot j k : Nat) :=
  Observed Γ U η (childKey shift slot) (.var j) (.var k) (entryF 0 H)

theorem TermDemand.map (h : TermDemand Γ U H η shift slot j k) (e : Force.extend g Γ Δ) :
    TermDemand Δ (g U) (g H) (g ∘ η) shift slot j k := Observed.demand h e

theorem TermDemand.read {r : Fin n} (s : TermDemand Γ U H η shift slot j k) (A : Base Γ)
    (at15 : Pf Γ (.eq (η 15) r) (2^229)) (atj : Pf Γ (.eq (η j) x) (2^229))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ r' w i h, ChildFields Δ (g H) (g r) (g x) (g (η k)) r' w i h shift slot → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+800) := by
  obtain ⟨h,u,v,key,left,right,row⟩ := s
  have l := argEq (a:=η j) (b:=u) A left.val atj
  have z := Order.AtRank.symm (x:=η k) (y:=v) (by decide) A.eq right.val
  have R := shiftEntryZero A row (pad (Order.AtRank.refl (by decide) A.eq h) (by decide))
    (pad l (by decide)) (pad z (by decide))
  refine Value.openBinary (op:=.pair) (α:=.bin .add (.var 15) (.lit shift)) (β:=.lit slot)
    (d:=max d (2^230)+404) key ?_
  intro o Δ f e r' w a b pair
  refine a.openBinary (d:=max d (2^230)+8) ?_
  intro m Θ g t y i p q sum
  let v := Force.comp e t
  have B := A.map v
  have ix := argEq (a:=g (f (η 15))) (b:=y) B p.val (carry v at15)
  have S := shiftSum (c:=g r') B ix (pad (Order.AtRank.refl (k:=K) (by decide) B.eq i) (by decide)) sum
  have F := carry v R
  rw [entryMap] at F
  let P := plus (g (f r)) i (g r')
  let Q := entryF 0 (g (f H)) (g (f h)) (g (f x)) (g (f (η k)))
  let u := Force.comp (Force.addContext Θ P) (Force.addContext (P::Θ) Q)
  let m := Force.comp t u
  let w' := Force.comp v u
  have pr := mapPair m (show Pf Δ (pairF r' w (f h)) 0 from pair)
  have no := go w' (g r') (g w) i (g (f h))
    ⟨(a.map m).num.enlarge (by decide) le_rfl,(b.map m).num.enlarge (by decide) le_rfl,
     (q.map u).num.enlarge (by decide) le_rfl,(key.map w').num.enlarge (by decide) le_rfl,
     (q.map u).val,(b.map m).val,get (.tail _ List.mem_cons_self),pr,get List.mem_cons_self⟩
  have small := entrySize (k:=0) (by decide) (g (f H)) (g (f h)) (g (f x)) (g (f (η k)))
  have step := (extra P F).cut no
  have cut := S.cut step
  apply cut.enlarge _ (by omega)
  simp only [Function.comp_apply,price,K,depth,DecoderArithmetic.Unpair.plusDepth]
  omega
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
