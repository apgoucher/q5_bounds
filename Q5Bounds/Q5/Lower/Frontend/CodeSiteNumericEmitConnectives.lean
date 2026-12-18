import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect

/-! # Emission of binary connectives and negation -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get ap carry)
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
open Source.Forcing.Decoder (four)
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}
open Row.MP.Tag (mapPair mapLit)
open Root.Proof (entrySize)
variable {h j' r' k' u v' i' t' : Fin n}

/-! ## Passing the actual emitted subformula to a child proof

The demand and the output may give different representatives of
zero or of a variable. Move the three arguments together, then add
the resulting row in the same context as the output fields. -/

section
private theorem shiftEntry (A : Base Γ) (row : Pf Γ (entryF 1 H x y z) 0)
    (ha : Pf Γ (.eq x a) (2^229+20)) (hb : Pf Γ (.eq y b) (2^229+20))
    (hc : Pf Γ (.eq z c) (2^229+20)) : Pf Γ (entryF 1 H a b c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (Source.Forcing.Decoder.four H x y z)
      (Source.Forcing.Decoder.four H a b c) (2^229+25) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq H
      exact ⟨pad t (by decide),pad t (by decide)⟩
    · exact ⟨pad ha (by decide),Order.AtRank.symm (by decide) A.eq ha⟩
    · exact ⟨pad hb (by decide),Order.AtRank.symm (by decide) A.eq hb⟩
    exact ⟨pad hc (by decide),Order.AtRank.symm (by decide) A.eq hc⟩
  have s := entrySize (k:=1) (by decide) (0 : Fin 4) 1 2 3
  have t := Order.AtRank.congr A.eq (entryF 1 0 1 2 3)
    (by unfold K;omega) _ _ u (by decide)
  rw [entryMap,entryMap] at t
  exact pad (ap t row) (by omega)

def Demand (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n) (j k : Nat) :=
  Observed Γ U η (.lit 0) (.var j) (.var k) (entryF 1 H)

theorem Demand.map (h : Demand Γ U H η j k) (e : Force.extend g Γ Δ) :
    Demand Δ (g U) (g H) (g ∘ η) j k := Observed.demand h e

theorem Demand.read (h : Demand Γ U H η j k) (A : Base Γ)
    (zero : Pf Γ (numeralF z 0) 0) (left : Pf Γ (.eq (η j) x) (2^229))
    (right : Pf Γ (.eq (η k) y) (2^229))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (entryF 1 H z x y) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+4) := by
  obtain ⟨u,v,w,l,m,r,t⟩ := h
  have same := Row.MP.Witness.Reach.Pure.zeroUnique (x:=u) (y:=z) A
    l.val.arithmetic zero.arithmetic
  have a := Order.AtRank.trans (by decide) A.eq
    (Order.AtRank.symm (x:=η j) (y:=v) (by decide) A.eq m.val) left
  have b := Order.AtRank.trans (by decide) A.eq
    (Order.AtRank.symm (x:=η k) (y:=w) (by decide) A.eq r.val) right
  have ok := shiftEntry A t (same.enlarge (by decide) (by decide))
    (pad a (by decide)) (pad b (by decide))
  have q := go (Force.addContext Γ (entryF 1 H z x y)) (get List.mem_cons_self)
  apply (ok.cut q).enlarge _ (by omega)
  have := entrySize (k:=1) (by decide) H z x y
  simp only [price,K,depth]; omega
end

/-! ## Child requests of an emitted Boolean connective -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.bi from Q5Bounds.Q5.Lower.RootMatch

abbrev biCode (op : Nat) := MatrixEval.RejectRoot.Numeric.Emit.bi op (.var 18) (.var 19)

theorem binaryRule (op : Nat) (small : op ∈ [5,6,7,8]) :
    selected false [op] =
    .demand 1 (.lit 0) (.var 16) (.var 18)
      (.demand 1 (.lit 0) (.var 17) (.var 19)
        (.output (MatrixEval.op op (.var 16) (.var 17)) (biCode op))) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at small
  rcases small with rfl|rfl|rfl|rfl <;> rfl

def BinaryUse (Γ : List (HF.Formula n)) (U H z x y b : Fin n) (op d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ (η : Nat → Fin o) v, Pf Δ (number (η 18)) 0 → Pf Δ (number (η 19)) 0 →
    Pf Δ (entryF 1 (g H) (g z) (g x) (η 18)) 0 →
    Pf Δ (entryF 1 (g H) (g z) (g y) (η 19)) 0 →
    Value Δ (g U) η (biCode op) v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d

variable {op : Nat}
theorem BinaryUse.map (t : BinaryUse Γ U H z x y b op d) (e : Force.extend g Γ Δ) :
    BinaryUse Δ (g U) (g H) (g z) (g x) (g y) (g b) op d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

theorem readBinary (A : Base Γ) (zero : Pf Γ (numeralF z 0) 0)
    (first : Demand Γ U H η 16 18) (second : Demand Γ U H η 17 19)
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (at16 : Pf Γ (.eq (η 16) x) (2^229)) (at17 : Pf Γ (.eq (η 17) y) (2^229))
    (out : Value Γ U η (biCode op) v) (eq : Pf Γ (.eq v b) (2^228))
    (go : BinaryUse Γ U H z x y b op d) : Pf Γ .bot (max d (2^230)+8) := by
  have left := Order.AtRank.refl (k:=K) (by decide) A.eq (η 18)
  have right := Order.AtRank.refl (k:=K) (by decide) A.eq (η 19)
  refine pad (first.read (d:=max d (2^230)+4) (y:=η 18) A zero at16 (pad left (by decide)) ?_) (by omega)
  intro Δ e l
  refine (second.map e).read (d:=d) (y:=η 19) (A.map e) (mapLit e zero)
    (x:=y) (carry e at17) (pad (carry e right) (by decide)) ?_
  intro Θ f r
  let h := Force.comp e f
  have ll := carry f l
  rw [entryMap] at ll
  exact go h η v ((num h nx).enlarge (by decide) le_rfl) ((num h ny).enlarge (by decide) le_rfl)
    ll r (out.map h) (carry h eq)
end

/-! ## Inversion at a binary propositional row in the least emission table -/

section
variable {op : Nat}

private theorem align (A : Base Γ) (outer : Pf Γ (pairF t' r' a) 0)
    (inner : Pf Γ (pairF x y r') 0) (zero : Pf Γ (numeralF z 0) 0)
    (first : Demand Γ U H η 16 18) (second : Demand Γ U H η 17 19)
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (code : Value Γ U η (MatrixEval.op op (.var 16) (.var 17)) c)
    (out : Value Γ U η (biCode op) v) (src : Pf Γ (.eq c a) (2^228))
    (dst : Pf Γ (.eq v b) (2^228)) (use : BinaryUse Γ U H z x y b op d) :
    Pf Γ .bot (max d (2^230)+800) := by
  refine Value.openBinary (op:=.pair) (α:=.lit op) (β:=.bin .pair (.var 16) (.var 17))
    (d:=max d (2^230)+404) code ?_
  intro m Δ f e t p _ val pr
  have r := projectPair (A.map e) (carry e src) pr (mapPair e outer)
  refine val.openBinary (d:=max d (2^230)+8) ?_
  intro o Θ g j p q l s pair
  let w := Force.comp e j
  have B := A.map w
  have ch := projectPair B (carry j r.2) pair (mapPair j (mapPair e inner))
  have a' := Order.AtRank.trans (x:=g (f (η 16))) (y:=p) (by decide) B.eq l.val ch.1
  have b' := Order.AtRank.trans (x:=g (f (η 17))) (y:=q) (by decide) B.eq s.val ch.2
  exact readBinary B (mapLit w zero) (first.map w) (second.map w) (num w nx) (num w ny)
    (pad a' (by decide)) (pad b' (by decide)) (out.map w) (carry w dst) (use.map w)

theorem binary (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (op : Nat) (small : op ∈ [5,6,7,8]) (tag : Pf Γ (numeralF t' op) 0)
    (outer : Pf Γ (pairF t' r' a) 0) (inner : Pf Γ (pairF x y r') 0)
    (zero : Pf Γ (numeralF z 0) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ (η : Nat → Fin o) v, Pf Δ (number (η 18)) 0 → Pf Δ (number (η 19)) 0 →
      Pf Δ (entryF 1 (g H) (g z) (g x) (η 18)) 0 →
      Pf Δ (entryF 1 (g H) (g z) (g y) (η 19)) 0 →
      Value Δ (g U) η (biCode op) v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have lab : op ≤ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    omega
  refine pad (inversion (d:=max d (2^230)+1000) A fixed false
    (.node lab tag outer (.done _)) (by simp) row ?_) (by omega)
  intro m Δ f e i p r v addr η names br
  rw [binaryRule op small,Branch] at br
  have first : Demand Δ (f U) (f H) η 16 18 := br.1
  have y' := br.2
  rw [Branch] at y'
  have second : Demand Δ (f U) (f H) η 17 19 := y'.1
  refine reveal (d:=max d (2^230)+800) (A.map e) addr y'.2 ?_
  intro o Θ g j _ _ _ _ code out _ eq vv
  let w := Force.comp e j
  have main : BinaryUse Γ U H z x y b op d := go
  exact align (A.map w) (mapPair w outer) (mapPair w inner) (mapLit w zero)
    (first.map j) (second.map j) (num j names.dstA) (num j names.dstB) code out eq vv (main.map w)
end

/-! ## The translated negation is an implication to falsum -/

section
def negCode := MatrixEval.op 7 (E.var 18) lowCode

theorem negRule : selected false [4] =
    .demand 1 (.lit 0) (.var 16) (.var 18) (.output (.bin .pair (.lit 4) (.var 16)) negCode) := rfl

def NegUse (Γ : List (HF.Formula n)) (H z x b : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ i j p q t u, Pf Δ (numeralF i 7) 0 → Pf Δ (pairF i j (g b)) 0 →
    Pf Δ (pairF p q j) 0 → Pf Δ (numeralF t 0) 0 → Pf Δ (numeralF u 0) 0 →
    Pf Δ (pairF t u q) 0 → Pf Δ (number p) 0 → Pf Δ (entryF 1 (g H) (g z) (g x) p) 0 →
    Pf Δ .bot d

theorem readNeg (A : Base Γ) (zero : Pf Γ (numeralF z 0) 0)
    (child : Demand Γ U H η 16 18) (at16 : Pf Γ (.eq (η 16) x) (2^229))
    (out : Value Γ U η negCode y) (eq : Pf Γ (.eq y b) (2^228))
    (go : NegUse Γ H z x b d) : Pf Γ .bot (max d (2^230)+1200) := by
  refine pad (Value.pairAt (α:=.lit 7) (β:=.bin .pair (.var 18) lowCode)
    (d:=max d (2^230)+796) out A eq ?_) (by omega)
  intro m Δ g e i j num7 right pr
  refine right.openBinary (d:=max d (2^230)+400) ?_
  intro o Θ f h p q left low rest
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0) (d:=max d (2^230)+4) low ?_
  intro o' Λ k m t u tt uu last
  let v := Force.comp h m
  let w := Force.comp e v
  refine (child.map w).read (d:=d) (A.map w) (mapLit w zero)
    (carry w at16) (y:=k p) (pad (left.map m).val (by decide)) ?_
  intro Φ s hit
  let r := Force.comp m s
  let r' := Force.comp v s
  have h₁ := mapPair r' pr
  have h₂ := mapPair r (show Pf Θ (pairF p q (f j)) 0 from rest)
  have h₃ := mapPair s (show Pf Λ (pairF t u (k q)) 0 from last)
  exact go (Force.comp w s) (k (f i)) (k (f j)) (k p) (k q) t u
    (num7.map r').val h₁ h₂ (tt.map s).val (uu.map s).val h₃
    ((left.map r).num.enlarge (by decide) le_rfl) hit

theorem NegUse.map (t : NegUse Γ H z x b d) (e : Force.extend g Γ Δ) :
    NegUse Δ (g H) (g z) (g x) (g b) d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h
end

section
private theorem alignNegation (A : Base Γ) (src : Pf Γ (pairF t' x a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (child : Demand Γ U H η 16 18)
    (code : Value Γ U η (.bin .pair (.lit 4) (.var 16)) c)
    (out : Value Γ U η negCode y) (eq : Pf Γ (.eq c a) (2^228))
    (vv : Pf Γ (.eq y b) (2^228)) (go : NegUse Γ H z x b d) :
    Pf Γ .bot (max d (2^230)+1596) := by
  refine code.openBinary (d:=max d (2^230)+1200) ?_
  intro o' Λ k l t x' _ atx pr
  have z' := projectPair (A.map l) (carry l eq) pr (mapPair l src)
  have a' := Order.AtRank.trans (x:=k (η 16)) (y:=x') (by decide) (A.map l).eq atx.val z'.2
  exact readNeg (A.map l) (mapLit l zero) (child.map l) (pad a' (by decide))
    (out.map l) (carry l vv) (go.map l)

theorem neg (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (lab : Pf Γ (numeralF t' 4) 0) (src : Pf Γ (pairF t' x a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i j p q t u, Pf Δ (numeralF i 7) 0 → Pf Δ (pairF i j (g b)) 0 →
      Pf Δ (pairF p q j) 0 → Pf Δ (numeralF t 0) 0 → Pf Δ (numeralF u 0) 0 →
      Pf Δ (pairF t u q) 0 → Pf Δ (number p) 0 → Pf Δ (entryF 1 (g H) (g z) (g x) p) 0 →
      Pf Δ .bot d) : Pf Γ .bot (max d (2^230)+70000) := by
  refine pad (inversion (d:=max d (2^230)+1796) A h false
    (.node (by decide) lab src (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η _ br
  rw [negRule,Branch] at br
  have child : Demand Δ (f U) (f H) η 16 18 := br.1
  refine reveal (d:=max d (2^230)+1596) (A.map e) addr br.2 ?_
  intro o Θ g j _ _ _ _ code out _ eq vv
  let w := Force.comp e j
  have Q : NegUse Γ H z x b d := go
  exact alignNegation (A.map w) (mapPair w src) (mapLit w zero) (child.map j) code out eq vv (Q.map w)
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
