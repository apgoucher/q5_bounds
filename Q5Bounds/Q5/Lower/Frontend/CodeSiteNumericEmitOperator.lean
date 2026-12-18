import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastScan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleHead

/-! # The emission operator and its closure -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Fits Stage)
open Strong (Pf K pad get ap carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Trail (done)
open Probe.Logic.Special.Alignment (indexMap)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
open private Line.rename_number Line.rename_ex Line.rename_and Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

/-! ## The one-step emission operator

The inputs are i,Y,U. Registers 15 to 19 represent arbitrary numbers.
A term rule additionally binds register 20 below two. Each intermediate
expression value is bound over the live region. In a demand the field
triple must be present in Y. The output triple must have address i. -/

section
def bindNum (U : Fin n) (p : HF.Formula (n+1)) : HF.Formula n :=
  ex (andF (.mem 0 U.succ) (andF (number 0) p))

def opGraph : MatrixEval.Op → Fin n → Fin n → Fin n → HF.Formula n
  | .pair => pairF
  | .add => VonNeumannArithmetic.plus
  | .mul => fun _ _ _ => .bot

def graph : E → {n : Nat} → Fin n → (Nat → Fin n) → Fin n → HF.Formula n
  | .var j, _, _, η, x => .eq (η j) x
  | .lit j, _, _, _, x => numeralF x j
  | .bin op α β, _, U, η, x =>
    bindNum U <| bindNum U.succ <|
      andF (graph α U.succ.succ (Fin.succ ∘ Fin.succ ∘ η) 1) <|
      andF (graph β U.succ.succ (Fin.succ ∘ Fin.succ ∘ η) 0)
        (opGraph op 1 0 x.succ.succ)

def triple (U : Fin n) (η : Nat → Fin n) (α β γ : E) (q : HF.Formula (n+3)) :
    HF.Formula n :=
  let e := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η
  let V := U.succ.succ.succ
  bindNum U <| bindNum U.succ <| bindNum U.succ.succ <|
    andF (graph α V e 2) <| andF (graph β V e 1) <| andF (graph γ V e 0) q

def applies (U Y i : Fin n) (η : Nat → Fin n) (m : Bool) : Rule → HF.Formula n
  | .both a b => orF (applies U Y i η m a) (applies U Y i η m b)
  | .demand j h a b rest =>
    andF (triple U η h a b (entryF j Y.succ.succ.succ 2 1 0)) (applies U Y i η m rest)
  | .output a b => triple U η (key m) a b
      (Alignment.index (tag m) i.succ.succ.succ 2 1 0)

def args (w x y a b z : Fin n) (j : Nat) :=
  if j = 15 then w else if j = 16 then x else if j = 17 then y else
  if j = 18 then a else if j = 19 then b else z

def small (U z : Fin n) : HF.Formula n :=
  bindNum U (andF (numeralF 0 2) (.mem z.succ 0))

def choose (U Y i w x y a b : Fin n) :=
  orF (bindNum U (andF (small U.succ 0)
    (applies U.succ Y.succ i.succ (args w.succ x.succ y.succ a.succ b.succ 0) true terms)))
    (applies U Y i (args w x y a b w) false formulas)

def stepAt (U Y i : Fin n) : HF.Formula n :=
  bindNum U <| bindNum U.succ <| bindNum U.succ.succ <|
  bindNum U.succ.succ.succ <| bindNum U.succ.succ.succ.succ <|
  choose U.succ.succ.succ.succ.succ Y.succ.succ.succ.succ.succ i.succ.succ.succ.succ.succ
    4 3 2 1 0

def operator : HF.Formula 5 := stepAt 2 1 0
end

/-! ## Changing the slots in the emission operator -/

section
theorem bindMap (g : Fin n → Fin o) (p : HF.Formula (n+1)) :
    rename g (bindNum U p) = bindNum (g U) (rename (Fin.cases 0 (Fin.succ ∘ g)) p) := by
  rw [bindNum,Line.rename_ex,Line.rename_and,Line.rename_and,Line.rename_number]
  rfl

theorem opMap (g : Fin n → Fin o) (op : MatrixEval.Op) :
    rename g (opGraph op x y z) = opGraph op (g x) (g y) (g z) := by
  cases op
  all_goals simp only [opGraph,Line.rename_plus,Line.rename_pair,rename]

theorem graphMap (g : Fin n → Fin o) :
    rename g (graph α U η x) = graph α (g U) (g ∘ η) (g x) := by
  induction α generalizing n o with
  | var => rfl
  | lit => exact Line.rename_num .. 
  | bin op a b u v =>
    rw [graph,bindMap,bindMap,Line.rename_and,Line.rename_and,u,v,opMap]
    rfl

theorem tripleMap (g : Fin n → Fin o) {P : HF.Formula (n+3)} :
    rename g (triple U η α β γ P) = triple (g U) (g ∘ η) α β γ
      (rename (Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ g)))) P) := by
  simp only [triple,bindMap,Line.rename_and,graphMap]
  rfl

theorem appliesMap (g : Fin n → Fin o) :
    rename g (applies U Y i η mode r) = applies (g U) (g Y) (g i) (g ∘ η) mode r := by
  induction r with
  | both _ _ h j => rw [applies,Line.rename_or,h,j,applies]
  | output =>
    rw [applies,tripleMap,Alignment.indexMap]
    rfl
  | demand _ _ _ _ _ h =>
    rw [applies,Line.rename_and,tripleMap,entryMap,h]
    rfl

theorem argsMap (g : Fin n → Fin o) :
    g ∘ args x y z a b c = args (g x) (g y) (g z) (g a) (g b) (g c) := by
  funext j
  simp only [Function.comp_apply,args]
  split_ifs <;> rfl

theorem smallMap (g : Fin n → Fin o) :
    rename g (small U x) = small (g U) (g x) := by
  rw [small,bindMap,Line.rename_and,Line.rename_num,rename]
  rfl

theorem chooseMap (g : Fin n → Fin o) :
    rename g (choose U Y i x y z a b) = choose (g U) (g Y) (g i) (g x) (g y) (g z) (g a) (g b) := by
  rw [choose,Line.rename_or,bindMap,Line.rename_and,smallMap,appliesMap,appliesMap,argsMap,argsMap]
  rfl

theorem stepMap (g : Fin n → Fin o) :
    rename g (stepAt U Y i) = stepAt (g U) (g Y) (g i) := by
  rw [stepAt,bindMap,bindMap,bindMap,bindMap,bindMap,chooseMap]
  rfl

theorem operatorAt :
    Strong.test operator (Source.Forcing.Decoder.four Y U a b) i = stepAt U Y i := by
  rw [Strong.test,operator,stepMap]
  rfl
end

/-! ## Each evaluation witness proves its graph in the live universe -/

section
open private Root.Proof.Scan.live from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph
open Root.ScanSize (height)
variable {σ : Nat → Fin n} {p' : HF.Formula (n+1)}

theorem put (G : Ground Γ U) (x : Fin n) (nx : AddSeed.Pf Γ (number x) 2048)
    (h : Fits Γ (rename (atSlot x) p') d) :
    Fits Γ (bindNum U p') (max d 2050+60) := by
  unfold bindNum
  refine Fits.pad (Fits.some (d:=max 2050 (max 2048 d + 24)+24) x ?_) (by omega)
  rw [Line.rename_and,rename,Line.rename_and,Line.rename_number]
  exact (done (Root.Proof.Scan.live G nx)).and
    ((done (nx.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)).and h)

def Agree (k : Nat) (η σ : Nat → Fin n) :=
  ∀ j, 15 ≤ j → j ≤ k → η j = σ j

theorem Agree.map (eq : Agree k η σ) (g : Fin n → Fin o) :
    Agree k (g ∘ η) (g ∘ σ) := fun j lo hi => congrArg g (eq j lo hi)

private theorem binaryIntro {op : MatrixEval.Op} {u v : Nat}
    (G : Ground Γ U) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0)
    (l : Fits Γ (graph α U σ x) (5000*u+5000))
    (r : Fits Γ (graph β U σ y) (5000*v+5000))
    (p : AddSeed.Pf Γ (opGraph op x y z) 0) :
    Fits Γ (graph (.bin op α β) U σ z) (5000*(max u v+1)+5000) := by
  rw [graph]
  let b := max (5000*u+5000) (max (5000*v+5000) 0 + 24)+24
  refine Fits.pad (put (d:=max b 2050+60) G x (AddSeed.pad nx (by decide)) ?_)
    (by unfold b; omega)
  rw [bindMap]
  refine put (d:=b) G y (AddSeed.pad ny (by decide)) ?_
  rw [Line.rename_comp,Line.rename_and,Line.rename_and,graphMap,graphMap,opMap]
  exact l.and (r.and (done (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)))

private theorem graphIntroAux (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (h : Eval Γ η α x) (ok : legal k α = true) :
    Fits Γ (graph α U σ x) (5000*height α+5000) := by
  induction h with
  | var j n =>
    simp only [legal,decide_eq_true_eq] at ok
    rw [graph,eq j ok.1 ok.2]
    exact done ((A.facts.data.basis.env.refl _).enlarge (by decide) (by rw [height];decide))
  | lit _ _ p =>
    rw [graph,height]
    exact done (p.enlarge (by decide) (by decide))
  | pair l r _ p hl hr =>
    simp only [legal,Bool.and_eq_true] at ok
    rw [height]
    exact binaryIntro (op:=.pair) G l.numeric r.numeric (hl ok.1) (hr ok.2) p
  | add l r _ p hl hr =>
    simp only [legal,Bool.and_eq_true] at ok
    rw [height]
    exact binaryIntro (op:=.add) G l.numeric r.numeric (hl ok.1) (hr ok.2) p

theorem graphIntro (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (h : Eval Γ η α x) (ok : Cheap k α) : Fits Γ (graph α U σ x) 2000000 :=
  (graphIntroAux A G eq h ok.1).pad (by have := ok.2.1;omega)

theorem writeTriple {P : HF.Formula (n+3)} (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (ex : Eval Γ η α x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hx : Cheap k α) (hy : Cheap k β) (hz : Cheap k γ)
    (body : Pf Γ (rename (atSlot z ∘ Fin.cases 0 (Fin.succ ∘ atSlot y) ∘
      Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ atSlot x))) P) d) :
    Fits Γ (triple U σ α β γ P) (max 2000000 d+300) := by
  let price := max 2000000 (max 2000000 (max 2000000 d + 24) + 24) + 24
  unfold triple
  refine Fits.pad (put (d:=max (max price 2050+60) 2050+60) G x
    (AddSeed.pad ex.numeric (by decide)) ?_) (by unfold price;omega)
  rw [bindMap]
  refine put (d:=max price 2050+60) G y (AddSeed.pad ey.numeric (by decide)) ?_
  rw [bindMap,bindMap]
  refine put (d:=price) G z (AddSeed.pad ez.numeric (by decide)) ?_
  rw [Line.rename_comp,Line.rename_comp,Line.rename_and,Line.rename_and,Line.rename_and,
    graphMap,graphMap,graphMap]
  exact (graphIntro A G eq ex hx).and ((graphIntro A G eq ey hy).and
    ((graphIntro A G eq ez hz).and (done body)))
end

/-! ## Closing a row in the least emission table

Reading a demand fixes one positive row. The rule for the subtree
retains that very witness when preparing a proof at the output.
Only the output chooses an address and invokes the fixed point. -/

section
open Root.Proof (entered entrySize)
open private Probe.Calc.literalChoice from Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
variable {σ : Nat → Fin n}

/-- A height allowance for assembling the selected disjunct. -/
def credits : Rule → Nat
  | .both a b => max (credits a) (credits b) + 13
  | .demand _ _ _ _ tail => max 2000300 (credits tail) + 24
  | .output _ _ => 2000300

def Insert (Γ : List (HF.Formula n)) (U H : Fin n) (σ : Nat → Fin n) (m : Bool) (r : Rule) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ i, AddSeed.Pf Δ (number i) 0 →
      Fits Δ (applies (g U) (g H) i (g ∘ σ) m r) (credits r) → Pf Δ (.mem i (g H)) (2^232)

private theorem demandIntro (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (ex : Eval Γ η α x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hx : Cheap k α) (hy : Cheap k β) (hz : Cheap k γ)
    (hit : Pf Γ (entryF j H x y z) 0) :
    Fits Γ (triple U σ α β γ (entryF j H.succ.succ.succ 2 1 0)) 2000300 := by
  refine writeTriple (d:=0) A G eq ex ey ez hx hy hz ?_
  rw [entryMap]
  exact hit

private theorem restrict (A : Base Γ) (G : Ground Γ U)
    (s : Insert Γ U H σ mode (.demand j α β γ r))
    (eq : Agree k η σ) (ex : Eval Γ η α x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hx : Cheap k α) (hy : Cheap k β) (hz : Cheap k γ)
    (hit : Pf Γ (entryF j H x y z) 0) : Insert Γ U H σ mode r := by
  intro m Δ g e i ni part
  refine s e i ni ?_
  rw [applies,credits]
  have h := carry e hit
  rw [entryMap] at h
  exact (demandIntro (A.map e) (G.map e) (eq.map g)
    (ex.map e) (ey.map e) (ez.map e) hx hy hz h).and part

private theorem finish (A : Base Γ) (G : Ground Γ U) (eq : Agree (width mode) η σ)
    (s : Insert Γ U H σ mode (.output β γ))
    (ex : Eval Γ η (key mode) x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hy : Cheap (width mode) β) (hz : Cheap (width mode) γ) :
    Pf Γ (entryF (tag mode) H x y z) (2^239) := by
  have hk : tag mode ≤ 1 := by cases mode <;> decide
  have hx : Cheap (width mode) (key mode) := by cases mode <;> decide
  let R := entryF (tag mode) H x y z
  let N := R.imp .bot
  let u := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (2^232+30000) := by
    refine pad (Probe.Calc.literalChoice (d:=2^232+12000) (j:=tag mode) (A.map u)
      (by omega) ?_) (by omega)
    intro m Δ f e l nl lab
    have h := Force.comp u e
    refine pad (Root.withNumericAddress (d:=2^232+100) (A.map h) nl lab (num h ex.numeric)
      (num h ey.numeric) (num h ez.numeric) ?_) (by decide)
    intro m' Θ g e' i a b ni addr
    have w := Force.comp h e'
    have out := s w i ni (by
      rw [applies,credits]
      refine writeTriple (d:=132) (A.map w) (G.map w) (eq.map _) (ex.map w) (ey.map w)
        (ez.map w) hx hy hz ?_
      rw [Alignment.indexMap]
      exact addr.read hk)
    have no := carry (Force.comp e e') (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N R at no
    rw [rename,rename,entryMap] at no
    exact pad (ap no (entered hk addr out)) (by decide)
  apply no.impI.classical.enlarge _ (by decide)
  simp only [N,price,depth,K,R]
  have := entrySize hk H x y z
  omega

theorem fromInsert (A : Base Γ) (G : Ground Γ U) (eq : Agree (width mode) η σ)
    (s : Insert Γ U H σ mode r) (ok : checkedAt mode r = true) : Closed Γ H η mode r := by
  induction r generalizing n with
  | both a b left right =>
    rw [Closed]
    rw [checkedAt,Bool.and_eq_true] at ok
    constructor
    · refine left A G eq ?_ ok.1
      intro m Δ g e i ni t
      refine s e i ni ?_
      rw [credits,applies]
      exact (t.left _).pad (by omega)
    · refine right A G eq ?_ ok.2
      intro m Δ g e i ni t
      refine s e i ni ?_
      rw [credits,applies]
      exact (t.right _).pad (by omega)
  | demand j α β γ rest ih =>
    simp only [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,hx,hy,hz⟩,tail⟩ := ok
    rw [Closed]
    intro m Δ g e x y z ex ey ez hit
    have r : Insert Δ (g U) (g H) (g ∘ σ) mode (.demand j α β γ rest) :=
      fun i => s (Force.comp e i)
    exact ih (A.map e) (G.map e) (eq.map g)
      (restrict (A.map e) (G.map e) r (eq.map g) ex ey ez hx hy hz hit) tail
  | output β γ =>
    rw [checkedAt,decide_eq_true_eq] at ok
    rw [Closed]
    intro m Δ g e x y z ex ey ez
    exact finish (A.map e) (G.map e) (eq.map g) (fun i => s (Force.comp e i))
      ex ey ez ok.1 ok.2
end

/-! ## Closure from the fixed point on the decoder's own numbers

This is introduction at an arbitrary numerical assignment. The number
representing each intermediate expression is already present in the
current universe. No evaluation in the standard naturals enters the
object proof. -/

section
private theorem smallIntro (A : Base Γ) (G : Ground Γ U)
    (two : AddSeed.Pf Γ (numeralF x 2) 0) (lt : AddSeed.Pf Γ (.mem z x) 0) :
    Fits Γ (small U z) 2110 := by
  have nx := Probe.literalNumber A.facts (show 2 ≤ 31 by decide) (AddSeed.pad two (by decide))
  refine put (d:=24) G x (AddSeed.pad nx (by decide)) ?_
  rw [Line.rename_and,Line.rename_num,rename]
  exact (done (two.enlarge (by decide) le_rfl)).and (done (lt.enlarge (by decide) le_rfl))

private theorem chooseTerm (A : Base Γ) (G : Ground Γ U)
    (nz : AddSeed.Pf Γ (number z) 0)
    (small : ∃ t, AddSeed.Pf Γ (numeralF t 2) 0 ∧ AddSeed.Pf Γ (.mem z t) 0)
    (proof : Fits Γ (applies U H i (args x y a b c z) true terms) (credits terms)) :
    Fits Γ (choose U H i x y a b c) 3000000 := by
  obtain ⟨t,two,lt⟩ := small
  unfold choose
  refine Fits.pad (Fits.left _ (put (d:=max 2110 (credits terms)+24) G z
    (AddSeed.pad nz (by decide)) ?_)) (by decide)
  rw [Line.rename_and,smallMap,appliesMap,argsMap]
  exact (smallIntro A G two lt).and proof

private theorem chooseFormula
    (proof : Fits Γ (applies U H i (args x y a b c x) false formulas) (credits formulas)) :
    Fits Γ (choose U H i x y a b c) 3000000 :=
  (proof.right _).pad (by decide)

private theorem block (G : Ground Γ U)
    (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (nc : AddSeed.Pf Γ (number c) 0)
    (proof : Fits Γ (choose U H i x y a b c) 3000000) :
    Fits Γ (stepAt U H i) 3000300 := by
  unfold stepAt
  refine put (d:=3000240) G x (AddSeed.pad nx (by decide)) ?_
  rw [bindMap]
  refine put (d:=3000180) G y (AddSeed.pad ny (by decide)) ?_
  rw [bindMap,bindMap]
  refine put (d:=3000120) G a (AddSeed.pad na (by decide)) ?_
  rw [bindMap,bindMap,bindMap]
  refine put (d:=3000060) G b (AddSeed.pad nb (by decide)) ?_
  rw [bindMap,bindMap,bindMap,bindMap]
  refine put (d:=3000000) G c (AddSeed.pad nc (by decide)) ?_
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp,Line.rename_comp,chooseMap]
  exact proof

private theorem writeAt (dom : Least.Domain Γ U N)
    (h : Least.Fixed Γ operator N U U U H)
    (ni : AddSeed.Pf Γ (number i) 0)
    (body : Fits Γ (stepAt U H i) 3000300) : Pf Γ (.mem i H) (2^232) := by
  have q := dom.mem (ni.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  have setup := h.small
  apply Strong.pad (h.into (e:=3000300) q ?_) (by decide)
  rw [operatorAt]
  apply body
  have r := GraphKit.depth_rename (Fin.cases i (Source.Forcing.Decoder.four H U U U)) operator
  change depth (Strong.test operator (Source.Forcing.Decoder.four H U U U) i) = _ at r
  rw [operatorAt] at r
  omega

private theorem matchArgs (h : k = 19 ∨ k = 20)
    (z : Fin n) (last : k = 20 → η 20 = z) :
    Agree k η (args (η 15) (η 16) (η 17) (η 18) (η 19) z) := by
  intro j lo hi
  have : j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact last (by omega)

theorem closure (A : Base Γ) (G : Ground Γ U) (dom : Least.Domain Γ U N)
    (h : Least.Fixed Γ operator N U U U H) : EmissionClosed Γ H := by
  intro o Δ f e η mode nums bound
  have enough : 19 ≤ width mode := by cases mode <;> decide
  have all : ∀ j, 15 ≤ j → j ≤ 19 → AddSeed.Pf Δ (number (η j)) 0 :=
    fun j lo hi => nums j lo (hi.trans enough)
  have gen : ∀ {m} {Θ : List (HF.Formula m)} {g : Fin o → Fin m},
      Force.extend g Δ Θ → ∀ i, AddSeed.Pf Θ (number i) 0 →
      Fits Θ (choose (g (f U)) (g (f H)) i (g (η 15)) (g (η 16))
        (g (η 17)) (g (η 18)) (g (η 19))) 3000000 → Pf Θ (.mem i (g (f H))) (2^232) := by
    intro m Θ g u i ni proof
    let k := Force.comp e u
    exact writeAt (dom.map k) (h.map k) ni (block (G.map k)
      (num u (all 15 (by decide) (by decide))) (num u (all 16 (by decide) (by decide)))
      (num u (all 17 (by decide) (by decide))) (num u (all 18 (by decide) (by decide)))
      (num u (all 19 (by decide) (by decide))) proof)
  cases mode with
  | false =>
    have w := matchArgs (η:=η) (k:=width false) (.inl rfl) (η 15) (by intro h; cases h)
    refine fromInsert (A.map e) (G.map e) w ?_ formulasChecked.1
    intro m Θ g u i ni proof
    rw [argsMap] at proof
    exact gen u i ni (chooseFormula proof)
  | true =>
    have w := matchArgs (η:=η) (k:=width true) (.inr rfl) (η 20) (fun _ => rfl)
    refine fromInsert (A.map e) (G.map e) w ?_ termsChecked.1
    intro m Θ g u i ni proof
    rw [argsMap] at proof
    obtain ⟨t,two,lt⟩ := bound rfl
    let k := Force.comp e u
    exact gen u i ni (chooseTerm (A.map k) (G.map k)
      (num u (nums 20 (by decide) le_rfl)) ⟨g t,liftNum u two,DecoderArithmetic.Values.carry u lt⟩ proof)
end

/-! ## Size and monotonicity of the emission operator

Check arithmetic atoms once by renaming. There is no expansion of the
large arithmetic formulas when we traverse the fifteen emission rules.
-/

section
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
open GraphKit (depth_and depth_ex)
open Greatest (check)
open Root.ScanSize (height)

private theorem numSize (x : Fin n) (j : Nat) : depth (numeralF x j) ≤ 5*j+9 := by
  induction j generalizing n with
  | zero => rw [numeralF]; exact of_decide_eq_true rfl
  | succ j ih =>
    rw [numeralF,depth_ex,depth_and,AddAdvance.succDepth]
    have := ih (0 : Fin (n+1))
    omega

local macro "localSlot" : tactic => `(tactic| (
  intro hu
  have he := congrArg Fin.val hu
  simp only [Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at he
  omega))

private def Safe (Y : Fin n) (F : HF.Formula n) (d : Nat) :=
  depth F ≤ d ∧ check true Y F = true

private theorem absent {l : Nat} (F : HF.Formula l) (b : Bool) (g : Fin l → Fin n)
    (clear : ∀ j, g j ≠ Y) : check b Y (rename g F) = true := by
  induction F generalizing n b with
  | bot => rfl
  | mem x y | eq x y => simp [rename, check, clear]
  | imp p q hp hq =>
    rw [rename, check, hp _ g clear, hq _ g clear]; rfl
  | all p ih =>
    rw [rename, check]
    apply ih
    exact Fin.cases (show (0 : Fin (n+1)) ≠ Y.succ by localSlot) (fun j => by simpa using clear j)

private theorem arguments {a b c d : Fin n}
    (a' : a ≠ Y) (b' : b ≠ Y) (c' : c ≠ Y) (d' : d ≠ Y) :
    ∀ j, Source.Forcing.Decoder.four a b c d j ≠ Y :=
  Fin.cases a' (Fin.cases b' (Fin.cases c' (Fin.cases d' (fun j => j.elim0))))

private theorem numberOK (u : x ≠ Y) : Safe Y (number x) 19 := by
  refine ⟨(AddAdvance.numDepth _).le, ?_⟩
  have h := absent (number (0 : Fin 1)) true (fun _ => x) (fun _ => u)
  rw [Line.rename_number] at h
  exact h

private theorem litOK (u : x ≠ Y) (bound : j ≤ 31) : Safe Y (numeralF x j) 180 := by
  refine ⟨(numSize ..).trans (by omega), ?_⟩
  have h := absent (numeralF (0 : Fin 1) j) true (fun _ => x) (fun _ => u)
  rw [Line.rename_num] at h
  exact h

private theorem opOK (op : MatrixEval.Op) (a : x ≠ Y) (b : y ≠ Y) (c : z ≠ Y) :
    Safe Y (opGraph op x y z) 180 := by
  have h := absent (opGraph op 0 1 2) true (Source.Forcing.Decoder.four x y z z) (arguments a b c c)
  cases op with
  | pair =>
    rw [opGraph, Line.rename_pair] at h
    exact ⟨(Row.MP.Tag.size ..).le.trans (by decide),h⟩
  | add =>
    rw [opGraph, Line.rename_plus] at h
    exact ⟨(AddAdvance.graphDepth ..).le.trans (by decide),h⟩
  | mul => exact ⟨by rw [opGraph,depth]; decide,rfl⟩

private theorem indexOK (small : j ≤ 1) (a : i ≠ Y) (b : x ≠ Y) (c : y ≠ Y) (e : z ≠ Y) :
    Safe Y (Alignment.index j i x y z) 180 := by
  have h := absent (Alignment.index j 0 1 2 3) true (Source.Forcing.Decoder.four i x y z) (arguments a b c e)
  rw [indexMap] at h
  exact ⟨Alignment.indexSize small ..,h⟩

variable {F P' : HF.Formula n} {l : Nat}

private theorem Safe.pad (h : Safe Y F d) (le : d ≤ l) : Safe Y F l := ⟨h.1.trans le,h.2⟩

private theorem Safe.and (h : Safe Y F d) (t : Safe Y P' l) :
    Safe Y (andF F P') (max d l + 3) := by
  constructor
  · rw [depth_and]; have := h.1; have := t.1; omega
  · simp only [andF,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,h.2,t.2]; rfl

private theorem Safe.or (h : Safe Y F d) (t : Safe Y P' l) :
    Safe Y (orF F P') (max d l + 2) := by
  constructor
  · simp only [orF,LaverWA0.VonNeumannArithmetic.neg,depth]; have := h.1; have := t.1; omega
  · simp only [orF,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,h.2,t.2]; rfl

private theorem bind {p : HF.Formula (n+1)} (_a : U ≠ Y) (h : Safe Y.succ p d) :
    Safe Y (bindNum U p) (max 19 d + 9) := by
  have v := numberOK (x:=(0 : Fin (n+1))) (Y:=Y.succ) (by localSlot)
  have w : Safe Y.succ (.mem 0 U.succ) 0 := ⟨le_rfl,by simp [check]; localSlot⟩
  have t := w.and (v.and h)
  constructor
  · rw [bindNum,depth_ex]; have := t.1; omega
  · simp only [bindNum,ex,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,t.2]; rfl

private theorem graphOK (a : U ≠ Y) (v : ∀ j, η j ≠ Y) (w : x ≠ Y)
    (q : legal k α = true) : Safe Y (graph α U η x) (180 + 24 * height α) := by
  induction α generalizing n with
  | var j =>
    rw [graph,height]
    exact ⟨by rw [depth];decide,by simp [check,v,w]⟩
  | lit j => exact litOK w (of_decide_eq_true q)
  | bin op l r ih jh =>
    have lr : legal k l = true ∧ legal k r = true := by
      cases op <;> simp [legal] at q <;> exact q
    have ay : U.succ ≠ Y.succ := by simpa
    have av : U.succ.succ ≠ Y.succ.succ := by simpa
    have vv : ∀ j, (Fin.succ ∘ Fin.succ ∘ η) j ≠ Y.succ.succ := by simp [v]
    have hl := ih (x:=1) av vv (by localSlot) lr.1
    have hr := jh (x:=0) av vv (by localSlot) lr.2
    have ho := opOK (x:=1) (y:=0) (z:=x.succ.succ) (Y:=Y.succ.succ)
      op (by localSlot) (by localSlot) (by simpa)
    rw [graph, height]
    exact (bind a (bind ay (hl.and (hr.and ho)))).pad (by omega)

private theorem entryOK (s : j ≤ 1) (a : x ≠ Y) (b : y ≠ Y) (c : z ≠ Y) :
    Safe Y (entryF j Y x y z) 190 := by
  have h := indexOK (i:=(0 : Fin (n+1))) (Y:=Y.succ) (x:=x.succ) (y:=y.succ) (z:=z.succ)
    s (by localSlot) (by simpa) (by simpa) (by simpa)
  have t : Safe Y.succ (.mem 0 Y.succ) 0 := ⟨le_rfl,by simp [check]; localSlot⟩
  exact ⟨Root.Proof.entrySize s ..,by
    simp only [entryF,ex,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,(t.and h).2]; rfl⟩

private theorem tripleOK {p : HF.Formula (n+3)}
    (a : U ≠ Y) (v : ∀ j, η j ≠ Y)
    (l : Cheap k α) (r : Cheap k β) (s : Cheap k γ)
    (t : Safe Y.succ.succ.succ p 190) : Safe Y (triple U η α β γ p) 8000 := by
  have u : U.succ.succ.succ ≠ Y.succ.succ.succ := by simpa
  have w : ∀ j, (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) j ≠ Y.succ.succ.succ := by simp [v]
  have x := graphOK (x:=2) u w (by localSlot) l.1
  have y := graphOK (x:=1) u w (by localSlot) r.1
  have z := graphOK (x:=0) u w (by localSlot) s.1
  have q := bind (U:=U.succ.succ) (by simpa) (x.and (y.and (z.and t)))
  have f := bind (U:=U.succ) (by simpa) q
  have := l.2.1
  have := r.2.1
  have := s.2.1
  exact (bind a f).pad (by omega)

private theorem keyOK (m : Bool) : Cheap (width m) (key m) := by
  cases m <;> decide +kernel

private def rankBound : Rule → Nat
  | .both l r => max (rankBound l) (rankBound r) + 2
  | .demand _ _ _ _ r => max 8000 (rankBound r) + 3
  | .output .. => 8000

private theorem rulesOK (a : U ≠ Y) (v : ∀ j, η j ≠ Y) (z : i ≠ Y)
    (q : checkedAt mode r = true) : Safe Y (applies U Y i η mode r) (rankBound r) := by
  induction r with
  | both l r ih jh =>
    rw [checkedAt,Bool.and_eq_true] at q
    rw [applies,rankBound]
    exact ((ih q.1).or (jh q.2))
  | demand j α β γ rest ih =>
    rw [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨⟨s,ha,hb,hc⟩,t⟩ := q
    have e := entryOK (Y:=Y.succ.succ.succ) (x:=2) (y:=1) (z:=0)
      s (by localSlot) (by localSlot) (by localSlot)
    rw [applies,rankBound]
    exact ((tripleOK a v ha hb hc e).and (ih t))
  | output α β =>
    rw [checkedAt,decide_eq_true_eq] at q
    have e := indexOK (i:=i.succ.succ.succ) (Y:=Y.succ.succ.succ) (x:=2) (y:=1) (z:=0)
      (j:=tag mode) (by cases mode <;> decide) (by simpa) (by localSlot) (by localSlot) (by localSlot)
    rw [applies,rankBound]
    exact (tripleOK a v (keyOK mode) q.1 q.2 (e.pad (by decide))).pad (by decide)

private theorem stepOK : Safe (1 : Fin 5) operator 8400 := by
  have smallOK : Safe (7 : Fin 11) (small 8 0) 240 := by
    have l := litOK (Y:=(8 : Fin 12)) (x:=0) (j:=2) (by decide) (by decide)
    have t : Safe (8 : Fin 12) (.mem 1 0) 0 := ⟨le_rfl,rfl⟩
    exact (bind (U:=8) (Y:=7) (by decide) (l.and t)).pad (by decide)
  have left := rulesOK (Y:=(7 : Fin 11)) (U:=8) (i:=6)
    (η:=args 5 4 3 2 1 0) (by decide)
    (by intro j; unfold args; repeat' first | decide | split) (by decide) termsChecked.1
  have right := rulesOK (Y:=(6 : Fin 10)) (U:=7) (i:=5)
    (η:=args 4 3 2 1 0 4) (by decide)
    (by intro j; unfold args; repeat' first | decide | split) (by decide) formulasChecked.1
  have a := (bind (U:=7) (Y:=6) (by decide) (smallOK.and left)).or right
  have h : Safe (6 : Fin 10) (choose 7 6 5 4 3 2 1 0) 8300 := a.pad (by decide +kernel)
  have h := bind (U:=6) (Y:=5) (n:=9) (by decide) h
  have h := bind (U:=5) (Y:=4) (n:=8) (by decide) h
  have h := bind (U:=4) (Y:=3) (n:=7) (by decide) h
  have h := bind (U:=3) (Y:=2) (n:=6) (by decide) h
  exact (bind (U:=2) (Y:=1) (n:=5) (by decide) h).pad (by decide)

theorem operatorDepth : depth operator ≤ 8400 := stepOK.1
theorem operatorPositive : check true 1 operator = true := stepOK.2
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
