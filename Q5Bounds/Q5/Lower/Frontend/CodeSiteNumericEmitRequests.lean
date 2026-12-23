import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives

/-! # Arithmetic, comparison and quantifier requests -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get extra carry)
open GraphKit (depth)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Root.Proof (entryMap)
open Root.Proof.Scan
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}
open Row.MP.Tag (mapPair mapLit)
open Root.Proof (entrySize)
variable {h j' r' k' u v' i' t' : Fin n}

variable {p' w o' h' i₀ : Fin n}

/-! ## Reading the shift, result index and argument list of a term row -/

section
theorem readApp {op : Nat} (A : Base Γ)
    (mid : Pf Γ (pairF o' a b) 0) (src : Pf Γ (pairF t' b y) 0)
    (keys : Pf Γ (pairF r' z h) 0)
    (head : Value Γ U η (key true) i)
    (code : Value Γ U η (MatrixEval.app op α) c)
    (eq : Pf Γ (.eq i h) (2^228)) (ev : Pf Γ (.eq c y) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ l, Pf Δ (.eq (g (η 15)) (g r')) (2^229) → Pf Δ (.eq (g (η 20)) (g z)) (2^229) →
      Value Δ (g U) (g ∘ η) α l → Pf Δ (.eq l (g a)) (2^228+2^225+2^225) → Pf Δ .bot d) :
    Pf Γ .bot (d+1188) := by
  refine Value.openBinary (op:=.pair) (α:=.var 15) (β:=.var 20) (d:=d+792) head ?_
  intro m Δ f e t v ht hv p
  have w := projectPair (A.map e) (carry e eq) p (mapPair e keys)
  have r := Order.AtRank.trans (x:=f (η 15)) (y:=t) (by decide) (A.map e).eq ht.val w.1
  have s := Order.AtRank.trans (x:=f (η 20)) (y:=v) (by decide) (A.map e).eq hv.val w.2
  refine Value.openBinary (op:=.pair) (α:=.lit 2) (β:=.bin .pair (.lit op) α)
    (d:=d+396) (code.map e) ?_
  intro o Θ g j _ _ _ next outer
  let l := Force.comp e j
  have a' := projectPair (A.map l) (carry l ev) outer (mapPair l src)
  refine next.openBinary (d:=d) ?_
  intro o' Λ k u _ t _ ht inner
  let m := Force.comp l u
  have b' := projectPair (A.map m) (carry u a'.2) inner (mapPair u (mapPair l mid))
  let q := Force.comp j u
  exact go m t (pad (carry q r) (by decide)) (pad (carry q s) (by decide)) ht b'.2

theorem readFirst (A : Base Γ) (pr : Pf Γ (pairF x w a) 0)
    (args : Value Γ U η (.bin .pair (.var 16) α) c)
    (eq : Pf Γ (.eq c a) (2^228+2^225+2^225))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ l, Pf Δ (.eq (g (η 16)) (g x)) (2^229) →
      Value Δ (g U) (g ∘ η) α l → Pf Δ (.eq l (g w)) (2^228+2^225+2^225+2^225) → Pf Δ .bot d) :
    Pf Γ .bot (d+396) := by
  refine args.openBinary (d:=d) ?_
  intro m Δ f e t u ht rest inner
  have ch := projectPair (A.map e) (carry e eq) inner (mapPair e pr)
  have a' := Order.AtRank.trans (x:=f (η 16)) (y:=t) (by decide) (A.map e).eq ht.val ch.1
  exact go e u (pad a' (by decide)) rest ch.2
end

/-! ## Reading both recursive requests in an addition or multiplication emission -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.double
  MatrixEval.RejectRoot.Numeric.Emit.sum MatrixEval.RejectRoot.Numeric.Emit.prod
  from Q5Bounds.Q5.Lower.RootMatch
open MatrixEval.RejectRoot.Numeric

def doubleTag (mul : Bool) : Nat := if mul then 3 else 2

def doubleCode (mul : Bool) :=
  MatrixEval.RejectRoot.Numeric.Emit.double (.var 18) (.var 19)
    (if mul then MatrixEval.RejectRoot.Numeric.Emit.prod ArithmeticPath.canonical (.var 20)
     else MatrixEval.RejectRoot.Numeric.Emit.sum ArithmeticPath.canonical (.var 20))

theorem doubleRule (mul : Bool) : selected true [2,doubleTag mul] =
    .demand 0 (childKey 2 1) (.var 16) (.var 18)
      (.demand 0 (childKey 2 0) (.var 17) (.var 19)
        (.output (MatrixEval.binary (doubleTag mul) (.var 16) (.var 17)) (doubleCode mul))) := by
  cases mul <;> rfl

structure DoubleFields (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n)
    (r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' : Fin n) (mul : Bool) : Prop where
  nx : Pf Γ (number (η 18)) 0
  ny : Pf Γ (number (η 19)) 0
  left : ChildFields Γ H r x (η 18) r₁ w₁ o₁ h₁ 2 1
  right : ChildFields Γ H r y (η 19) r₂ w₂ o₂ h₂ 2 0
  target : Pf Γ (.eq (η 20) z) (2^229)
  out : Value Γ U η (doubleCode mul) p'
  eq : Pf Γ (.eq p' p) (2^228)

variable {mul : Bool}

theorem DoubleFields.map {r p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ : Fin n}
    (h : DoubleFields Γ U H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul)
    (e : Force.extend g Γ Δ) :
    DoubleFields Δ (g U) (g H) (g ∘ η) (g r) (g x) (g y) (g z) (g p)
      (g r₁) (g w₁) (g o₁) (g h₁) (g r₂) (g w₂) (g o₂) (g h₂) (g p') mul :=
  ⟨(num e (h.nx.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.ny.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    h.left.map e,h.right.map e,carry e h.target,h.out.map e,carry e h.eq⟩

def DoubleUse (Γ : List (HF.Formula n)) (U H r x y z p : Fin n) (mul : Bool) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ η r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p', DoubleFields Δ (g U) (g H) η (g r) (g x) (g y) (g z) (g p)
      r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul → Pf Δ .bot d

theorem DoubleUse.map {r p : Fin n} (t : DoubleUse Γ U H r x y z p mul d) (e : Force.extend g Γ Δ) :
    DoubleUse Δ (g U) (g H) (g r) (g x) (g y) (g z) (g p) mul d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

theorem doubleRead {r p : Fin n} (A : Base Γ)
    (l : TermDemand Γ U H η 2 1 16 18) (t : TermDemand Γ U H η 2 0 17 19)
    (slots : SlotsAt Γ η x r z) (at17 : Pf Γ (.eq (η 17) y) (2^229))
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (out : Value Γ U η (doubleCode mul) p') (eq : Pf Γ (.eq p' p) (2^228))
    (go : DoubleUse Γ U H r x y z p mul d) : Pf Γ .bot (max d (2^230)+1600) := by
  refine pad (l.read (d:=max d (2^230)+800) A slots.shift slots.index ?_) (by omega)
  intro m Δ f e r₁ w₁ o₁ h₁ first
  refine (t.map e).read (x:=f y) (d:=d) (A.map e) (slots.map e).shift (carry e at17) ?_
  intro o Θ g j r₂ w₂ o₂ h₂ second
  let w := Force.comp e j
  exact go w ((g ∘ f) ∘ η) (g r₁) (g w₁) (g o₁) (g h₁) r₂ w₂ o₂ h₂ (g (f p'))
    ⟨(num w nx).enlarge (by decide) le_rfl,(num w ny).enlarge (by decide) le_rfl,
     first.map j,second,(slots.map w).target,out.map w,carry w eq⟩
end

/-! ## Inverting the two arithmetic binary emission clauses -/

section
private theorem readSecond (A : Base Γ) (pr : Pf Γ (pairF y w a) 0)
    (args : Value Γ U η (.bin .pair (.var 17) (.lit 0)) c)
    (eq : Pf Γ (.eq c a) (2^228+2^225+2^225+2^225))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      Pf Δ (.eq (g (η 17)) (g y)) (2^229) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+400) := by
  refine args.openBinary (d:=max d (2^230)+4) ?_
  intro m Δ f e t u ht _ inner
  have ch := projectPair (A.map e) (carry e eq) inner (mapPair e pr)
  have a' := Order.AtRank.trans (x:=f (η 17)) (y:=t) (by decide) (A.map e).eq ht.val ch.1
  let j := Force.addContext Δ (.eq (f (η 17)) (f y))
  have no := go (Force.comp e j) (get List.mem_cons_self)
  apply (a'.cut no).enlarge _ (by omega)
  simp only [K,price,depth]; decide

theorem double {p r t : Fin n} (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (mul : Bool) (_zero : Pf Γ (numeralF w 0) 0)
    (op : Pf Γ (numeralF o' (doubleTag mul)) 0) (two : Pf Γ (numeralF t' 2) 0)
    (pr1 : Pf Γ (pairF y w t) 0) (pr2 : Pf Γ (pairF x t a) 0)
    (pr3 : Pf Γ (pairF o' a b) 0) (pr4 : Pf Γ (pairF t' b c) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h c p) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p', DoubleFields Δ (g U) (g H) η (g r) (g x) (g y) (g z) (g p)
        r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : DoubleUse Γ U H r x y z p mul d := go
  have lab : doubleTag mul ≤ 31 := by cases mul <;> decide
  refine pad (inversion (d:=max d (2^230)+3784) A fixed true
    (.node (by decide) two pr4 (.node lab op pr3 (.done _))) (by simp) row ?_) (by omega)
  intro m Δ f e i h' rr v addr η names br
  rw [doubleRule mul,Branch] at br
  have l : TermDemand Δ (f U) (f H) η 2 1 16 18 := br.1
  have next := br.2
  rw [Branch] at next
  have r' : TermDemand Δ (f U) (f H) η 2 0 17 19 := next.1

  refine reveal (d:=max d (2^230)+3584) (A.map e) addr next.2 ?_
  intro o Θ g j _ _ _ key code out eq ev vv
  let w := Force.comp e j
  refine readApp (op:=doubleTag mul) (α:=.bin .pair (.var 16) (.bin .pair (.var 17) (.lit 0)))
    (d:=max d (2^230)+2396) (A.map w) (mapPair w pr3) (mapPair w pr4) (mapPair w rz) key code eq ev ?_
  intro o' Λ k u _ at15 at20 args arg
  let q := Force.comp w u
  refine readFirst (d:=max d (2^230)+2000) (A.map q) (mapPair q pr2) args arg ?_
  intro n' Ψ a b _ at16 rest same
  let t := Force.comp q b
  refine pad (readSecond (d:=max d (2^230)+1600) (A.map t) (mapPair t pr1) rest same ?_) (by omega)
  intro n'' Ξ c p at17
  let bp := Force.comp b p
  let u' := Force.comp u bp
  let s := Force.comp j u'
  let h := Force.comp e s
  have slots : SlotsAt Ξ (((c ∘ a) ∘ k) ∘ g ∘ η)
      (c (a (k (g (f x))))) (c (a (k (g (f r))))) (c (a (k (g (f z))))) :=
    ⟨carry p at16,carry bp at15,carry bp at20⟩
  exact doubleRead (A.map h) (l.map s) (r'.map s) slots at17 (num s names.dstA)
    (num s names.dstB) (out.map u') (carry u' vv) (main.map h)
end

/-! ## The common body projection for comparison and quantifier codes -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Q5Bounds.Q5.Lower.RootMatch
open private shiftEntryZero from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables
open private argEq from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables
theorem readBody {op : Nat} (A : Base Γ) (outer : Pf Γ (pairF t' h a) 0)
    (inner : Pf Γ (pairF w u h) 0)
    (code : Value Γ U η (MatrixEval.quant op α) c) (src : Pf Γ (.eq c a) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ v, Value Δ (g U) (g ∘ η) α v → Pf Δ (.eq v (g u)) (2^228+2^225+2^225) →
      Pf Δ .bot d) : Pf Γ .bot (d+792) := by
  refine Value.openBinary (op:=.pair) (α:=.lit op) (β:=.bin .pair (.lit 0) α)
    (d:=d+396) code ?_
  intro m Δ f e t p _ val pr
  have r := projectPair (A.map e) (carry e src) pr (mapPair e outer)
  refine val.openBinary (d:=d) ?_
  intro o Θ g j _ v _ expr pair
  let l := Force.comp e j
  have ch := projectPair (A.map l) (carry j r.2) pair (mapPair j (mapPair e inner))
  exact go l v expr ch.2

def equalCode := MatrixEval.RejectRoot.Numeric.Emit.ex
  (MatrixEval.RejectRoot.Numeric.Emit.conj (.var 18) (.var 19))

def oneZero := E.bin .pair (.lit 1) (.lit 0)

theorem equalRule : selected false [3] =
    .demand 0 oneZero (.var 16) (.var 18)
      (.demand 0 oneZero (.var 17) (.var 19)
        (.output (MatrixEval.equal (E.var 16) (.var 17)) equalCode)) := rfl

structure AtOne (Γ : List (HF.Formula n)) (H x p o z h : Fin n) : Prop where
  no' : Pf Γ (number o) 0
  nz : Pf Γ (number z) 0
  nh : Pf Γ (number h) 0
  np : Pf Γ (number p) 0
  one : Pf Γ (numeralF o 1) 0
  zero : Pf Γ (numeralF z 0) 0
  pr : Pf Γ (pairF o z h) 0
  row : Pf Γ (entryF 0 H h x p) 0

theorem AtOne.map (s : AtOne Γ H x p' o' z h) (e : Force.extend g Γ Δ) :
    AtOne Δ (g H) (g x) (g p') (g o') (g z) (g h) := by
  have row := carry e s.row
  rw [entryMap] at row
  exact ⟨(num e (s.no'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nz.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nh.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.np.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e s.one,mapLit e s.zero,mapPair e s.pr,row⟩

def OneDemand (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n) (j k : Nat) :=
  Observed Γ U η oneZero (.var j) (.var k) (entryF 0 H)

theorem OneDemand.map (h : OneDemand Γ U H η j k) (e : Force.extend g Γ Δ) :
    OneDemand Δ (g U) (g H) (g ∘ η) j k := Observed.demand h e

theorem OneDemand.read (s : OneDemand Γ U H η j k) (A : Base Γ)
    (nk : AddSeed.Pf Γ (number (η k)) 0) (atj : Pf Γ (.eq (η j) x) (2^229))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ t z h, AtOne Δ (g H) (g x) (g (η k)) t z h → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+400) := by
  obtain ⟨h,u,v,key,left,right,row⟩ := s
  have l := argEq (a:=η j) (b:=u) A left.val atj
  have z := Order.AtRank.symm (x:=η k) (y:=v) (by decide) A.eq right.val
  have R := shiftEntryZero A row (pad (Order.AtRank.refl (by decide) A.eq h) (by decide))
    (pad l (by decide)) (pad z (by decide))
  refine Value.openBinary (op:=.pair) (α:=.lit 1) (β:=.lit 0)
    (d:=max d (2^230)+4) key ?_
  intro o Δ f e t w a b pair
  have F := carry e R
  rw [entryMap] at F
  let Q := entryF 0 (f H) (f h) (f x) (f (η k))
  let i := Force.addContext Δ Q
  let j := Force.comp e i
  have no := go j t w (f h)
    ⟨(a.map i).num.enlarge (by decide) le_rfl,(b.map i).num.enlarge (by decide) le_rfl,
      (key.map j).num.enlarge (by decide) le_rfl,(num j nk).enlarge (by decide) le_rfl,
      (a.map i).val,(b.map i).val,extra Q pair,get List.mem_cons_self⟩
  have small := entrySize (k:=0) (by decide) (f H) (f h) (f x) (f (η k))
  apply (F.cut no).enlarge _ (by omega)
  simp only [price,K,depth];omega
end

/-! ## Both child requests of an emitted equality at the common shift -/

section
def EqualUse (Γ : List (HF.Formula n)) (U H x y b : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ (η : Nat → Fin o) v o₁ z₁ h₁ o₂ z₂ h₂,
    AtOne Δ (g H) (g x) (η 18) o₁ z₁ h₁ → AtOne Δ (g H) (g y) (η 19) o₂ z₂ h₂ →
    Value Δ (g U) η equalCode v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d

theorem EqualUse.map (t : EqualUse Γ U H x y b d) (e : Force.extend g Γ Δ) :
    EqualUse Δ (g U) (g H) (g x) (g y) (g b) d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

private theorem readEqual (A : Base Γ)
    (l : OneDemand Γ U H η 16 18) (r : OneDemand Γ U H η 17 19)
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (at16 : Pf Γ (.eq (η 16) x) (2^229)) (at17 : Pf Γ (.eq (η 17) y) (2^229))
    (out : Value Γ U η equalCode v) (eq : Pf Γ (.eq v b) (2^228))
    (go : EqualUse Γ U H x y b d) : Pf Γ .bot (max d (2^230)+800) := by
  refine pad (l.read (d:=max d (2^230)+400) A nx at16 ?_) (by omega)
  intro m Δ f e o₁ z₁ h₁ first
  refine (r.map e).read (d:=d) (x:=f y) (A.map e) (num e ny) (carry e at17) ?_
  intro o Θ g j o₂ z₂ h₂ second
  let w := Force.comp e j
  exact go w ((g ∘ f) ∘ η) (g (f v)) (g o₁) (g z₁) (g h₁) o₂ z₂ h₂
    (first.map j) second (out.map w) (carry w eq)

theorem equal (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (tag : Pf Γ (numeralF t' 3) 0) (_zero : Pf Γ (numeralF i₀ 0) 0)
    (outer : Pf Γ (pairF t' w a) 0) (inner : Pf Γ (pairF i₀ u w) 0)
    (args : Pf Γ (pairF x y u) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ (η : Nat → Fin o) v o₁ z₁ h₁ o₂ z₂ h₂,
      AtOne Δ (g H) (g x) (η 18) o₁ z₁ h₁ → AtOne Δ (g H) (g y) (η 19) o₂ z₂ h₂ →
      Value Δ (g U) η equalCode v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : EqualUse Γ U H x y b d := go
  refine pad (inversion (d:=max d (2^230)+2188) A fixed false
    (.node (by decide) tag outer (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η names br
  rw [equalRule,Branch] at br
  have l : OneDemand Δ (f U) (f H) η 16 18 := br.1
  have next := br.2
  rw [Branch] at next
  have r' : OneDemand Δ (f U) (f H) η 17 19 := next.1
  refine reveal (d:=max d (2^230)+1988) (A.map e) addr next.2 ?_
  intro o Θ g j _ _ _ _ code out _ eq vv
  let h := Force.comp e j
  refine readBody (op:=3) (α:=.bin .pair (.var 16) (.var 17)) (d:=max d (2^230)+1196)
    (A.map h) (mapPair h outer) (mapPair h inner) code eq ?_
  intro m' Λ k q _ p same
  refine p.openBinary (d:=max d (2^230)+800) ?_
  intro o' Ψ a s x' y' atx aty pair
  let t := Force.comp q s
  let i := Force.comp j t
  let w := Force.comp e i
  have B := A.map w
  have ch := projectPair B (carry s same) pair (mapPair s (mapPair q (mapPair h args)))
  have left := Order.AtRank.trans (x:=a (k (g (η 16)))) (y:=x') (by decide) B.eq atx.val ch.1
  have right := Order.AtRank.trans (x:=a (k (g (η 17)))) (y:=y') (by decide) B.eq aty.val ch.2
  exact readEqual B (l.map i) (r'.map i) (num i names.dstA) (num i names.dstB)
    (pad left (by decide)) (pad right (by decide)) (out.map t) (carry t vv) (main.map w)
end

/-! ## Inversion of a recursive successor emission -/

section
private theorem child {p r : Fin n} (A : Base Γ)
    (ch : TermDemand Γ U H η 1 0 16 18) (slots : SlotsAt Γ η x r z)
    (num18 : AddSeed.Pf Γ (number (η 18)) 0)
    (out : Value Γ U η succCode p') (eq : Pf Γ (.eq p' p) (2^228))
    (go : SuccUse Γ U H r x z p d) : Pf Γ .bot (max d (2^230)+800) := by
  refine ch.read (d:=d) A slots.shift slots.index ?_
  intro o Δ g e r' w i h v
  exact go e (g ∘ η) r' w i h (g p') ⟨v.nr,v.nw,v.no',v.nh,
    (num e num18).enlarge (by decide) le_rfl,v.tag,v.slotTag,v.sum,v.key,v.row,
    (slots.map e).target,out.map e,carry e eq⟩

theorem succ {p r : Fin n} (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (_zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o' 1) 0) (two : Pf Γ (numeralF t' 2) 0)
    (pr1 : Pf Γ (pairF x w a) 0) (pr2 : Pf Γ (pairF o' a b) 0) (pr3 : Pf Γ (pairF t' b y) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h y p) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η r' w o' h' p', SuccFields Δ (g U) (g H) η (g r) (g x) (g z) (g p) r' w o' h' p' →
      Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : SuccUse Γ U H r x z p d := go
  refine pad (inversion (d:=max d (2^230)+2584) A fixed true
    (.node (by decide) two pr3 (.node (by decide) one pr2 (.done _))) (by decide) row ?_) (by omega)
  intro m Δ f e i h' rr v addr η names br
  rw [succRule,Branch] at br
  have ch : TermDemand Δ (f U) (f H) η 1 0 16 18 := br.1
  refine reveal (d:=max d (2^230)+2384) (A.map e) addr br.2 ?_
  intro o Θ g j _ _ _ key code out eq ev vv
  let w := Force.comp e j
  refine readApp (op:=1) (α:=.bin .pair (.var 16) (.lit 0)) (d:=max d (2^230)+1196)
    (A.map w) (mapPair w pr2) (mapPair w pr3) (mapPair w rz) key code eq ev ?_
  intro o' Λ k u _ at15 at20 args arg
  let q := Force.comp w u
  refine readFirst (d:=max d (2^230)+800) (A.map q) (mapPair q pr1) args arg ?_
  intro n' Ψ l v _ at16 _ _
  let t := Force.comp u v
  let s := Force.comp j t
  let h := Force.comp e s
  have slots : SlotsAt Ψ ((l ∘ k ∘ g) ∘ η) (l (k (g (f x)))) (l (k (g (f r)))) (l (k (g (f z)))) :=
    ⟨at16,carry v at15,carry v at20⟩
  exact child (A.map h) (ch.map s) slots (num s names.dstA) (out.map t) (carry t vv) (main.map h)
end

/-! ## Projection of the guarded binder and its demanded body row -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.all
  MatrixEval.RejectRoot.Numeric.Emit.dom MatrixEval.RejectRoot.Numeric.Emit.arr
  from Q5Bounds.Q5.Lower.RootMatch

def quantTag (all : Bool) := if all then 9 else 10

def domCode := MatrixEval.RejectRoot.Numeric.Emit.dom ArithmeticPath.canonical
def quantCode (all : Bool) :=
  if all then MatrixEval.RejectRoot.Numeric.Emit.all
    (MatrixEval.RejectRoot.Numeric.Emit.arr domCode (.var 18))
  else MatrixEval.RejectRoot.Numeric.Emit.ex
    (MatrixEval.RejectRoot.Numeric.Emit.conj domCode (.var 18))

theorem quantRule (all : Bool) : selected false [quantTag all] =
    .demand 1 (.lit 0) (.var 16) (.var 18)
      (.output (MatrixEval.quant (quantTag all) (E.var 16)) (quantCode all)) := by
  cases all <;> rfl

theorem quant (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (all : Bool) (tag : Pf Γ (numeralF t' (quantTag all)) 0) (zero : Pf Γ (numeralF z 0) 0)
    (outer : Pf Γ (pairF t' w a) 0) (inner : Pf Γ (pairF i₀ x w) 0)
    (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ (η : Nat → Fin o) v, Pf Δ (number (η 18)) 0 →
      Pf Δ (entryF 1 (g H) (g z) (g x) (η 18)) 0 →
      Value Δ (g U) η (quantCode all) v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have lab : quantTag all ≤ 31 := by cases all <;> decide
  refine pad (inversion (d:=max d (2^230)+996) A fixed false
    (.node lab tag outer (.done _)) (by simp) row ?_) (by omega)
  intro m Δ f e i p r v addr η names br
  rw [quantRule all,Branch] at br
  have l : Demand Δ (f U) (f H) η 16 18 := br.1
  refine reveal (d:=max d (2^230)+796) (A.map e) addr br.2 ?_
  intro o Θ g j _ _ y _ code out _ eq vv
  let h := Force.comp e j
  refine readBody (op:=quantTag all) (α:=.var 16) (d:=max d (2^230)+4)
    (A.map h) (mapPair h outer) (mapPair h inner) code eq ?_
  intro m' Λ k q y' p same
  let t := Force.comp j q
  let w := Force.comp e t
  let B := A.map w
  have x' := Order.AtRank.trans (x:=k (g (η 16))) (y:=y') (by decide) B.eq p.val same
  have n' := Order.AtRank.refl (k:=K) (by decide) B.eq (k (g (η 18)))
  refine (l.map t).read (d:=d) (y:=k (g (η 18))) B (mapLit w zero)
    (pad x' (by decide)) (pad n' (by decide)) ?_
  intro Ψ u hit
  let j' := Force.comp q u
  exact go (Force.comp w u) ((k ∘ g) ∘ η) (k y)
    ((num (Force.comp t u) names.dstA).enlarge (by decide) le_rfl) hit
    (out.map j') (carry j' vv)
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
