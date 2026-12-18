import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitOperator
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProject

/-! # Selecting an emission rule -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Probe.Logic.Special.Alignment (Address)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}
open GraphKit (depth_and depth_ex)

/-! ## Reading the bounded witnesses of an emission constructor

Keep the graph of the emitted expression intact. A client can open
exactly the outer operation without expanding the formula below it.
-/

section
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem takeNum (h : Pf Γ (bindNum U P) 0) (size : depth (bindNum U P) ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ P 0 → depth P ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+150) := by
  let T := andF (HF.Formula.mem 0 U.succ) (andF (number 0) P)
  let Θ := T :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ T
  rw [bindNum,depth_ex,depth_and,depth_and] at size
  have t : Pf Θ T 0 := get List.mem_cons_self
  have r := t.right (by unfold price K; rw [depth_and,depth_and]; omega)
  have b : price (andF (number 0) P) ≤ K := by rw [price,depth_and]; unfold K; omega
  have j := Force.addContext Θ (number 0)
  have k := Force.addContext (number 0 :: Θ) P
  have c := go (Force.comp (Force.comp i j) k) (AddSeed.get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (by omega)
  apply pad (h.exE (p:=T) (q:=.bot)
    ((c.inlineProof (extra _ (r.right b))).inlineProof (r.left b)) ?_ (of_decide_eq_true rfl)) (by omega)
  unfold T price K
  rw [depth_ex,depth_and,depth_and]
  omega

theorem splitAnd (h : Pf Γ (andF F J) 0) (size : depth (andF F J) ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ F 0 → Pf Δ J 0 → depth F ≤ 2^245 → depth J ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+48) := by
  have z : price (andF F J) ≤ K := by unfold price K; omega
  rw [depth_and] at size
  have i := Force.comp (Force.addContext Γ F) (Force.addContext (F::Γ) J)
  have t := go i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (by omega) (by omega)
  exact pad ((t.inlineProof (extra F (h.right z))).inlineProof (h.left z)) (by omega)

theorem splitOr (h : Pf Γ (orF F J) 0) (size : depth (orF F J) ≤ 2^245)
    (l : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ F 0 → depth F ≤ 2^245 → Pf Δ .bot d)
    (r : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ J 0 → depth J ≤ 2^245 → Pf Δ .bot e) :
    Pf Γ .bot (max d e+6) := by
  change depth (.imp (F.imp .bot) J) ≤ 2^245 at size
  rw [depth,depth] at size
  have neg : Pf Γ (F.imp .bot) (d+2) := by
    apply (l (Force.addContext Γ F) (get List.mem_cons_self) (by omega)).impI.enlarge _ le_rfl
    simp only [price,K,depth]; omega
  have last : Pf Γ (J.imp .bot) (e+2) := by
    apply (r (Force.addContext Γ J) (get List.mem_cons_self) (by omega)).impI.enlarge _ le_rfl
    simp only [price,K,depth]; omega
  exact pad (ap last (ap h neg)) (by omega)

theorem openOp {op : MatrixEval.Op} (h : Pf Γ (graph (.bin op α β) U η z) 0)
    (size : depth (graph (.bin op α β) U η z) ≤ 2^245)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y, AddSeed.Pf Δ (number x) 0 → AddSeed.Pf Δ (number y) 0 →
      Pf Δ (graph α (g U) (g ∘ η) x) 0 → Pf Δ (graph β (g U) (g ∘ η) y) 0 →
      Pf Δ (opGraph op x y (g z)) 0 → depth (graph α (g U) (g ∘ η) x) ≤ 2^245 →
      depth (graph β (g U) (g ∘ η) y) ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+396) := by
  rw [graph] at h size
  refine takeNum (d:=d+246) h size ?_
  intro Δ i nx a sa
  refine takeNum (d:=d+96) a sa ?_
  intro Θ j ny b sb
  refine splitAnd (d:=d+48) b sb ?_
  intro Λ k l m sl sm
  refine splitAnd (d:=d) m sm ?_
  intro Ξ u r s sr _
  let v := Force.comp k u
  exact go (Force.comp (Force.comp i j) v) 1 0 (num (Force.comp j v) nx)
    (num v ny) (l.weaken (fun _ hz => by simpa [renameId] using u _ hz)) r s sl sr
end

/-! ## One positive alternative at an actual emission address -/

section
structure Value (Γ : List (HF.Formula n)) (U : Fin n) (η : Nat → Fin n)
    (α : E) (x : Fin n) : Prop where
  num : AddSeed.Pf Γ (number x) 0
  val : Pf Γ (graph α U η x) 0
  size : depth (graph α U η x) ≤ 2^245

theorem Value.map (v : Value Γ U η α x) (e : Force.extend g Γ Δ) :
    Value Δ (g U) (g ∘ η) α (g x) := by
  have h := carry e v.val
  rw [graphMap] at h
  exact ⟨DecoderArithmetic.Values.num e v.num,h,by rw [← graphMap,depth_rename];exact v.size⟩

theorem Value.openBinary {op : MatrixEval.Op} (v : Value Γ U η (.bin op α β) z)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y, Value Δ (g U) (g ∘ η) α x → Value Δ (g U) (g ∘ η) β y →
      Pf Δ (opGraph op x y (g z)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+396) :=
  openOp v.val v.size
    (fun j x y nx ny l r p sl sr => go j x y ⟨nx,l,sl⟩ ⟨ny,r,sr⟩ p)

def Observed (Γ : List (HF.Formula n)) (U : Fin n) (η : Nat → Fin n) (α β γ : E)
    (Q : Fin n → Fin n → Fin n → HF.Formula n) :=
  ∃ x y z, Value Γ U η α x ∧ Value Γ U η β y ∧ Value Γ U η γ z ∧ Pf Γ (Q x y z) 0

def Branch (Γ : List (HF.Formula n)) (U H i : Fin n) (η : Nat → Fin n)
    (m : Bool) : Rule → Prop
  | .both l r => Branch Γ U H i η m l ∨ Branch Γ U H i η m r
  | .demand j h a b rest => Observed Γ U η h a b (entryF j H) ∧ Branch Γ U H i η m rest
  | .output a b => Observed Γ U η (key m) a b (Alignment.index (tag m) i)

theorem Observed.demand (v : Observed Γ U η α β γ (entryF j H)) (e : Force.extend g Γ Δ) :
    Observed Δ (g U) (g ∘ η) α β γ (entryF j (g H)) := by
  obtain ⟨x,y,z,h,a,b,t⟩ := v
  have p := carry e t
  rw [entryMap] at p
  exact ⟨g x,g y,g z,h.map e,a.map e,b.map e,p⟩

def toll : Rule → Nat
  | .both a b => max (toll a) (toll b)+6
  | .demand _ _ _ _ rest => toll rest+642
  | .output .. => 594

private theorem inspect {T : HF.Formula (n+3)}
    (h : Pf Γ (triple U η α β γ T) 0) (size : depth (triple U η α β γ T) ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula (n+3))}, Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ Δ →
      Value Δ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) α 2 →
      Value Δ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) β 1 →
      Value Δ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) γ 0 →
      Pf Δ T 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+594) := by
  unfold triple at h size
  refine takeNum (d:=d+444) h size ?_
  intro Δ i nx a sa
  refine takeNum (d:=d+294) a sa ?_
  intro Θ j ny b sb
  refine takeNum (d:=d+144) b sb ?_
  intro Λ k nz c sc
  refine splitAnd (d:=d+96) c sc ?_
  intro Ξ u hx p sx sp
  refine splitAnd (d:=d+48) p sp ?_
  intro Ψ v hy q sy sq
  refine splitAnd (d:=d) q sq ?_
  intro Φ w hz r sz _
  let t := Force.comp u (Force.comp v w)
  let a := Force.comp j (Force.comp k t)
  have left := carry (Force.comp v w) hx
  have mid := carry w hy
  rw [graphMap] at left mid
  have f := Force.comp i a
  have y := num (Force.comp k t) ny
  exact go f ⟨num a nx,left,sx⟩ ⟨y,mid,sy⟩
    ⟨num t nz,hz,sz⟩ r

theorem inspectRule (h : Pf Γ (applies U H i η mode r) 0)
    (size : depth (applies U H i η mode r) ≤ 2^245)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      Branch Δ (g U) (g H) (g i) (g ∘ η) mode r → Pf Δ .bot d) :
    Pf Γ .bot (d+toll r) := by
  induction r generalizing n with
  | output α β =>
    rw [applies] at h size
    rw [toll]
    refine inspect (d:=d) h size ?_
    intro Δ e x y z h
    exact go e ⟨2,1,0,x,y,z,h⟩
  | both a b l r =>
    rw [applies] at h size
    rw [toll]
    refine pad (splitOr (d:=d+toll a) (e:=d+toll b) h size ?_ ?_) (by omega)
    · intro Δ e h size
      exact l h size (fun u q => go (Force.comp e u) (.inl q))
    · intro Δ e h size
      exact r h size (fun u q => go (Force.comp e u) (.inr q))
  | demand j α β γ rest ih =>
    rw [applies] at h size
    rw [toll]
    refine pad (splitAnd (d:=d+toll rest+594) h size ?_) (by omega)
    intro Δ e x y sx sy
    refine inspect (d:=d+toll rest) x sx ?_
    intro Θ g a b c p
    have v : Observed Θ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η)
        α β γ (entryF j H.succ.succ.succ) := ⟨2,1,0,a,b,c,p⟩
    have w := carry g y
    rw [appliesMap] at w
    refine ih w (by rw [← appliesMap,depth_rename];exact sy) ?_
    intro m Φ f k result
    exact go (Force.comp e (Force.comp g k)) ⟨v.demand k,result⟩
end

/-! ## Recovering the emission constructor at an address

The least-set equation works on every address in H, including an
address that is nonstandard from the outside. Its six numerical
parameters are bound in the proof without an external search.
-/

section
open Root.Proof (withEntry)
variable {w : Fin n}

structure Available (Γ : List (HF.Formula n)) (η : Nat → Fin n) (m : Bool) : Prop where
  depth : AddSeed.Pf Γ (number (η 15)) 0
  srcA : AddSeed.Pf Γ (number (η 16)) 0
  srcB : AddSeed.Pf Γ (number (η 17)) 0
  dstA : AddSeed.Pf Γ (number (η 18)) 0
  dstB : AddSeed.Pf Γ (number (η 19)) 0
  target : AddSeed.Pf Γ (number (η 20)) 0
  bound : m = true → ∃ t, Pf Γ (numeralF t 2) 0 ∧ Pf Γ (.mem (η 20) t) 0

private theorem inspectChoose (h : Pf Γ (choose U H i w x y a b) 0)
    (size : depth (choose U H i w x y a b) ≤ 2^245)
    (nw : AddSeed.Pf Γ (number w) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η m, Available Δ η m →
      Branch Δ (g U) (g H) (g i) η m (if m then terms else formulas) → Pf Δ .bot d) :
    Pf Γ .bot (d+30000) := by
  rw [choose] at h size
  refine pad (splitOr (d:=d+20000) (e:=d+toll formulas) h size ?_ ?_)
    (by have : toll formulas ≤ 20000 := by decide
        omega)
  · intro Δ j p sp
    refine pad (takeNum (d:=d+19850) p sp ?_) (by omega)
    intro Θ k nz t st
    refine pad (splitAnd (d:=d+19000) t st ?_) (by omega)
    intro Λ l z u sz su
    rw [small] at z sz
    refine pad (takeNum (d:=d+18000) z sz ?_) (by omega)
    intro Φ m _ p sp
    refine pad (splitAnd (d:=d+toll terms) p sp ?_)
      (by have : toll terms ≤ 17000 := by decide
          omega)
    intro Ψ q two lt _ _
    let e := Force.comp m q
    let k' := Force.comp l e
    let f := Force.comp j (Force.comp k k')
    have src := carry e u
    rw [appliesMap] at src
    refine inspectRule (d:=d) src (by rw [← appliesMap,depth_rename];exact su) ?_
    intro o' Ξ g v br
    let r := Force.comp f v
    have t := carry v two
    rw [Line.rename_num] at t
    have grades := And.intro (num r nw) (And.intro (num r nx) (And.intro (num r ny) (And.intro (num r na) (num r nb))))
    obtain ⟨hw,hx,hy,ha,hb⟩ := grades
    exact go r ((g ∘ Fin.succ) ∘ args w.succ x.succ y.succ a.succ b.succ 0) true
      ⟨hw,hx,hy,ha,hb,
      num (Force.comp k' v) nz,fun _ => ⟨g 0,t,carry v lt⟩⟩ br
  · intro Δ e p sp
    refine inspectRule (d:=d) p sp ?_
    intro m Θ g u br
    let r := Force.comp e u
    exact go r _ false ⟨num r nw,num r nx,num r ny,num r na,num r nb,num r nw,by simp⟩ br

theorem inspectStep (h : Pf Γ (stepAt U H i) 0)
    (size : depth (stepAt U H i) ≤ 2^245)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η m, Available Δ η m →
      Branch Δ (g U) (g H) (g i) η m (if m then terms else formulas) → Pf Δ .bot d) :
    Pf Γ .bot (d+30750) := by
  unfold stepAt at h size
  refine takeNum (d:=d+30600) h size ?_
  intro Δ j nw t st
  refine takeNum (d:=d+30450) t st ?_
  intro Θ k nx u su
  refine takeNum (d:=d+30300) u su ?_
  intro Λ l ny a sa
  refine takeNum (d:=d+30150) a sa ?_
  intro Φ m na b sb
  refine takeNum (d:=d+30000) b sb ?_
  intro Ξ p nb c sc
  let e := Force.comp m p
  let e' := Force.comp l e
  let e'' := Force.comp k e'
  have w := num e'' nw
  have x := num e' nx
  have y := num e ny
  refine inspectChoose c sc w x y (num p na) nb ?_
  intro m Δ f t
  exact go (Force.comp (Force.comp j e'') t)

theorem inspectEntry (h : Least.Fixed Γ operator N U U U H) (smallK : k ≤ 1)
    (row : Pf Γ (entryF k H x y z) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i p r v, Address Δ k i (g x) (g y) (g z) p r v →
      ∀ η m, Available Δ η m →
      Branch Δ (g U) (g H) i η m (if m then terms else formulas) → Pf Δ .bot d) :
    Pf Γ .bot (d+34000) := by
  refine pad (withEntry (Q:=.bot) (d:=d+31000) smallK row (of_decide_eq_true rfl) ?_) (by omega)
  intro o Δ g j i p r v _ mem addr
  have read := ((h.map j).out mem).2
  have size := h.small
  let V := Source.Forcing.Decoder.four (g H) (g U) (g U) (g U)
  have sz : depth (Strong.test operator V i) ≤ 2^245 := by
    rw [Strong.test,depth_rename]
    omega
  unfold V at sz
  rw [operatorAt] at read sz
  let e := Force.addContext Δ (stepAt (g U) (g H) i)
  have bad := inspectStep (Γ:=stepAt (g U) (g H) i :: Δ) (d:=d) (get List.mem_cons_self) sz (by
    intro s Θ f l
    let u := Force.comp e l
    exact go (Force.comp j u) (f i) (f p) (f r) (f v) (addr.map u))
  exact pad (bad.inlineProof read) (by omega)
end

/-! ## Selecting an emission rule by its source tags

A short list of literal tags distinguishes all fifteen rules. After
checking the kind at the common address, read the first source pair.
Only applications in term position need the second source pair.
-/

section
variable {path : List Nat} {l' h s' w : Fin n}

inductive Path (Γ : List (HF.Formula n)) : List Nat → Fin n → Prop
  | done (x : Fin n) : Path Γ [] x
  | node {x y z : Fin n} {j : Nat} {rest : List Nat}
      (small : j ≤ 31) (lab : Pf Γ (numeralF x j) 0)
      (pair : Pf Γ (pairF x y z) 0) (next : Path Γ rest y) : Path Γ (j::rest) z

theorem Path.map (h : Path Γ path x) (e : Force.extend g Γ Δ) : Path Δ path (g x) := by
  induction h with
  | done => exact .done _
  | node small lab p _ ih =>
    have a := carry e lab
    have b := carry e p
    rw [Line.rename_num] at a
    rw [Line.rename_pair] at b
    exact .node small a b ih

def clash : List Nat → E → Bool
  | j::rest, .bin .pair (.lit k) γ => (decide (k ≤ 31 ∧ k ≠ j)) || clash rest γ
  | _,_ => false

theorem Path.different (A : Base Γ) (h : Path Γ path x) (v : Value Γ U η α y)
    (c : clash path α = true) (eq : Pf Γ (.eq y x) d) :
    Pf Γ .bot (d+2^226*path.length) := by
  induction path generalizing n α d with
  | nil => cases α <;> simp [clash] at c
  | cons j rest ih =>
    cases h with | @node x y z _ _ small lab p next =>
    obtain ⟨k,β,rfl⟩ : ∃ k β, α = E.bin .pair (.lit k) β := by
      cases α with
      | var | lit => simp [clash] at c
      | bin op a b =>
        cases op with
        | add | mul => simp [clash] at c
        | pair =>
          cases a with
          | var | bin => simp [clash] at c
          | lit i => exact ⟨i,b,rfl⟩
    rw [clash,Bool.or_eq_true,decide_eq_true_eq] at c
    rw [List.length_cons,Nat.mul_succ]
    refine pad (v.openBinary (d:=d+2^225+2^226*rest.length+66000) ?_) (by omega)
    intro o Δ g e i a l r pr
    have b := carry e p
    rw [Line.rename_pair] at b
    have w := projectPair (A.map e) (carry e eq) pr b
    rcases c with diff|tail
    · have lit := carry e lab
      rw [Line.rename_num] at lit
      exact pad (distinct (A.map e) small diff.1 diff.2 (pad lit (by decide))
        (k:=j) (pad l.val (by decide)) w.1) (by omega)
    exact pad (ih (A.map e) (next.map e) r tail w.2) (by omega)

def forbid (path : List Nat) : Rule → Bool
  | .both a b => forbid path a && forbid path b
  | .demand _ _ _ _ rest => forbid path rest
  | .output α _ => clash path α

theorem reject (A : Base Γ) (addr : Address Γ k i x y z h s' w)
    (hk : k ≤ 1) (u : Path Γ path y) (br : Branch Γ U H i η mode r)
    (blocked : tag mode ≠ k ∨ forbid path r = true) :
    Pf Γ .bot (2^229+2^226*path.length) := by
  induction r with
  | both a b left right =>
    rw [forbid,Bool.and_eq_true] at blocked
    rw [Branch] at br
    rcases br with h|h
    · exact left h (blocked.imp_right And.left)
    · exact right h (blocked.imp_right And.right)
  | demand _ _ _ _ _ ih =>
    rw [Branch] at br
    exact ih br.2 blocked
  | output α β =>
    rw [Branch] at br
    have hj : tag mode ≤ 1 := by cases mode <;> decide
    obtain ⟨d,a,b,v₁,v₂,v₃,t⟩ := br
    refine pad (Alignment.withAddress (p:=.bot) (d:=2^228+2^226*path.length)
      t hj (of_decide_eq_true rfl) ?_) (by omega)
    intro o Δ g e x' y' z' src
    have same := (A.map e).facts.data.basis.env.refl (g i)
    have fields := Root.Proof.Scan.project (A.map e) (same.enlarge (by decide) le_rfl)
      src (addr.map e)
    rcases blocked with ne|miss
    · exact pad (distinct (A.map e) (hk.trans (by decide)) (hj.trans (by decide))
        ne (addr.map e).label src.label fields.kind) (by omega)
    exact pad (Path.different (A.map e) (u.map e) (v₂.map e) miss fields.stack) (by omega)
end

/-! ## Keep just the alternatives compatible with the observed source tags -/

section
variable {path : List Nat} {h s' w : Fin n}

def trim (path : List Nat) : Rule → Rule
  | .both a b => if forbid path a then trim path b else
      if forbid path b then trim path a else .both (trim path a) (trim path b)
  | .demand j h a b rest => .demand j h a b (trim path rest)
  | .output a b => .output a b

theorem select (A : Base Γ) (addr : Address Γ k i x y z h s' w)
    (hk : k ≤ 1) (u : Path Γ path y) (br : Branch Γ U H i η mode r) :
    Branch Γ U H i η mode (trim path r) ∨ Pf Γ .bot (2^229+2^226*path.length) := by
  induction r with
  | output => exact .inl br
  | demand j a b c rest ih =>
    rw [Branch] at br
    rcases ih br.2 with t|bad
    · exact .inl ⟨br.1,t⟩
    · exact .inr bad
  | both a b left right =>
    rw [Branch] at br
    rw [trim]
    split
    · rename_i miss
      rcases br with h|h
      · exact .inr (reject A addr hk u h (.inr miss))
      · exact right h
    split
    · rename_i miss
      rcases br with h|h
      · exact left h
      · exact .inr (reject A addr hk u h (.inr miss))
    rw [Branch]
    rcases br with h|h
    · exact (left h).imp_left Or.inl
    · exact (right h).imp_left Or.inr

def selected (mode : Bool) (path : List Nat) :=
  trim path (if mode then terms else formulas)

theorem inversion (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (m : Bool) (u : Path Γ path y) (len : path.length ≤ 2)
    (row : Pf Γ (entryF (tag m) H x y z) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i p r v, Address Δ (tag m) i (g x) (g y) (g z) p r v →
      ∀ η, Available Δ η m →
      Branch Δ (g U) (g H) i η m (selected m path) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+34000) := by
  have hk : tag m ≤ 1 := by cases m <;> decide
  refine inspectEntry (d:=max d (2^230)) h hk row ?_
  intro o Δ g e i p r v addr η m' names br
  by_cases eq : m' = m
  · subst m'
    rcases select (A.map e) addr hk (u.map e) br with chosen|bad
    · exact pad (go e i p r v addr η names chosen) (le_max_left ..)
    · exact pad bad (by omega)
  have ne : tag m' ≠ tag m := by cases m <;> cases m' <;> first | contradiction | decide
  exact pad (reject (A.map e) addr hk (u.map e) br (.inl ne)) (by omega)

theorem reveal (A : Base Γ) (addr : Address Γ (tag mode) i x y z h s' w)
    (br : Branch Γ U H i η mode (.output α β))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ a b c, Value Δ (g U) (g ∘ η) (key mode) a →
      Value Δ (g U) (g ∘ η) α b → Value Δ (g U) (g ∘ η) β c →
      Pf Δ (.eq a (g x)) (2^228) → Pf Δ (.eq b (g y)) (2^228) →
      Pf Δ (.eq c (g z)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (d+200) := by
  have hk : tag mode ≤ 1 := by cases mode <;> decide
  rw [Branch] at br
  obtain ⟨a,b,c,l,m,n,v⟩ := br
  refine Alignment.withAddress (p:=.bot) (d:=d) v hk (of_decide_eq_true rfl) ?_
  intro o Δ g e x' y' z' src
  have same := (A.map e).facts.data.basis.env.refl (g i)
  have f := Root.Proof.Scan.project (A.map e) (same.enlarge (by decide) le_rfl)
    src (addr.map e)
  exact go e (g a) (g b) (g c) (l.map e) (m.map e) (n.map e)
    (pad f.code (by decide)) (pad f.stack (by decide)) (pad f.value (by decide))
end

/-! ## Reading the exact emitted code of falsum or truth -/

section
open SetArithmetic (three)
open DecoderArithmetic.Commutative (pairDepth)

private theorem changeOutput (A : Base Γ) (h : Pf Γ (pairF x y z) 0)
    (eq : Pf Γ (.eq z a) (2^228)) :
    Pf Γ (pairF x y a) (2^229) := by
  have u : Order.AtRank.Agree K Γ (three x y z) (three x y a) (2^228+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq x
      exact ⟨pad t (by decide),pad t (by decide)⟩
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq y
      exact ⟨pad t (by decide),pad t (by decide)⟩
    exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
  have t := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [pairDepth]; decide) _ _ u (by decide)
  rw [Line.rename_pair,Line.rename_pair,pairDepth] at t
  exact pad (ap t h) (by decide)

theorem Value.pairAt (v : Value Γ U η (.bin .pair α β) x) (A : Base Γ)
    (eq : Pf Γ (.eq x y) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ p q, Value Δ (g U) (g ∘ η) α p → Value Δ (g U) (g ∘ η) β q →
      Pf Δ (pairF p q (g y)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^229)+400) := by
  refine v.openBinary (d:=max d (2^229)+4) ?_
  intro o Δ g e p q l r h
  have m := changeOutput (A.map e) h (carry e eq)
  have i := Force.addContext Δ (pairF p q (g y))
  have u := go (Force.comp e i) p q (l.map i) (r.map i) (get List.mem_cons_self)
  exact (m.cut u).enlarge (max_le (max_le le_rfl (by simp only [price,depth,pairDepth];decide)) le_rfl) (by omega)

def lowCode := E.bin .pair (.lit 0) (.lit 0)
def highCode := E.bin .pair (.lit 7) (.bin .pair lowCode lowCode)

theorem zeroRule : selected false [0] = .output lowCode lowCode := rfl
theorem oneRule :
    selected false [1] = .output (.bin .pair (.lit 1) (.lit 0)) highCode := rfl

theorem bottom (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (t : Pf Γ (numeralF x 0) 0) (pr : Pf Γ (pairF x y a) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ u v, Pf Δ (numeralF u 0) 0 → Pf Δ (numeralF v 0) 0 →
      Pf Δ (pairF u v (g b)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  refine pad (inversion (d:=max d (2^229)+600) A h false
    (.node (by decide) t pr (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η _ br
  rw [zeroRule] at br
  refine reveal (d:=max d (2^229)+400) (A.map e) addr br ?_
  intro o Θ g k _ _ c _ _ w _ _ eq
  refine Value.pairAt (α:=.lit 0) (β:=.lit 0) (d:=d) w (A.map (Force.comp e k)) eq ?_
  intro o' Φ i u t v l r z
  exact go (Force.comp (Force.comp e k) u) t v l.val r.val z

private theorem pairCarry (e : Force.extend g Γ Δ) (h : Pf Γ (pairF x y z) 0) :
    Pf Δ (pairF (g x) (g y) (g z)) 0 := by
  have p := carry e h
  rw [Line.rename_pair] at p
  exact p

theorem top (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (t : Pf Γ (numeralF x 1) 0) (pr : Pf Γ (pairF x y a) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i j p q t u v w, Pf Δ (numeralF i 7) 0 → Pf Δ (pairF i j (g b)) 0 →
      Pf Δ (pairF p q j) 0 → Pf Δ (numeralF t 0) 0 → Pf Δ (numeralF u 0) 0 →
      Pf Δ (pairF t u p) 0 → Pf Δ (numeralF v 0) 0 → Pf Δ (numeralF w 0) 0 →
      Pf Δ (pairF v w q) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  refine pad (inversion (d:=max (d+1188) (2^229)+600) A h false
    (.node (by decide) t pr (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η _ br
  rw [oneRule] at br
  refine reveal (d:=max (d+1188) (2^229)+400) (A.map e) addr br ?_
  intro o Θ g k _ _ c _ _ w _ _ eq
  refine Value.pairAt (α:=.lit 7) (β:=.bin .pair lowCode lowCode) (d:=d+1188)
    w (A.map (Force.comp e k)) eq ?_
  intro o' Φ a u i j seven lr root
  refine lr.openBinary (d:=d+792) ?_
  intro n' Ξ b h p q l r mid
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0) (d:=d+396) l ?_
  intro n'' Ψ k' j' t z l1 l2 p'
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0) (d:=d) (r.map j') ?_
  intro n''' Ω s v x y r1 r2 q'
  let y' := Force.comp j' v
  let r' := Force.comp h y'
  let total := Force.comp (Force.comp (Force.comp e k) u) r'
  have root' := pairCarry r' root
  have mid' := pairCarry y' mid
  exact go total (s (k' (b i))) (s (k' (b j))) (s (k' p)) (s (k' q)) (s t) (s z) x y
    (seven.map r').val root' mid' (l1.map v).val
    (l2.map v).val (pairCarry v p') r1.val r2.val q'
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
