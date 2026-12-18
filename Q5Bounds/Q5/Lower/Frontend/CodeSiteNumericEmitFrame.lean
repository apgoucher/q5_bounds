import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRules

/-! # The radius of a translated row

For a term the first argument of the row is a pair. The scan tests only
the depth against the inner radius R. The second component is below two,
so strict growth on both sides puts the pair below the actual radius
J(R,2). For formulas the first argument is zero. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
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
namespace Emit
variable {T : Fin n}

structure Data (Γ : List (HF.Formula n)) (H : Fin n) (t : Stage B m) (f : Fin m → Fin n)
    (L R T s l M c v : Fin n) : Prop where
  A : Base Γ
  sheet : Sheet Γ Root.member (fun _ => H) T l M c v
  window : Window Γ L T l M c
  limit : t.Limit f L
  radius : Register t f 14 R
  len : Register t f 2 l
  value : Register t f 3 c
  factor : Register t f 4 M
  nr : AddSeed.Pf Γ (number R) 0
  ns : AddSeed.Pf Γ (number s) 0
  two : AddSeed.Pf Γ (numeralF s 2) 0
  pair : AddSeed.Pf Γ (pairF R s T) 0
  lt : AddSeed.Pf Γ (.mem R T) 0

theorem Data.map (h : Data Γ H t f L R T s l M c v) (e : Force.extend g Γ Δ) :
    Data Δ (g H) t (g ∘ f) (g L) (g R) (g T) (g s) (g l) (g M) (g c) (g v) := by
  have p := DecoderArithmetic.Values.carry e h.pair
  rw [Line.rename_pair] at p
  exact ⟨h.A.map e,h.sheet.map e,h.window.map e,h.limit.map g,h.radius.map g,
    h.len.map g,h.value.map g,h.factor.map g,num e h.nr,num e h.ns,liftNum e h.two,
    p,DecoderArithmetic.Values.carry e h.lt⟩

theorem Data.push (h : Data Γ H t f L R T s l M c v) (j : Nat) (hj : 15 ≤ j) (x : Fin n) :
    Data Γ H (t.push j) (Fin.cases x f) L R T s l M c v :=
  ⟨h.A,h.sheet,h.window,h.limit.push x j,h.radius.push x (by omega),h.len.push x (by omega),
    h.value.push x (by omega),h.factor.push x (by omega),h.nr,h.ns,h.two,h.pair,h.lt⟩

structure Frame (Γ : List (HF.Formula n)) (H : Fin n) (t : Stage B m) (f : Fin m → Fin n)
    (η : Nat → Fin n) (mode : Bool) (L R T s l M c v : Fin n) : Prop where
  data : Data Γ H t f L R T s l M c v
  regs : Regs Γ t f η (width mode)
  target : mode = true → AddSeed.Pf Γ (.mem (η 20) s) 0

theorem Frame.map (h : Frame Γ H t f η mode L R T s l M c v) (e : Force.extend g Γ Δ) :
    Frame Δ (g H) t (g ∘ f) (g ∘ η) mode (g L) (g R) (g T) (g s) (g l) (g M) (g c) (g v) :=
  ⟨h.data.map e,h.regs.map e,fun p => DecoderArithmetic.Values.carry e (h.target p)⟩

private theorem withTriple (h : Frame Γ H t f η mode L R T s l M c v)
    (ok : Cheap (width mode) α) (oa : Cheap (width mode) β) (ob : Cheap (width mode) γ)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
      Force.extend g Γ Δ → ∀ x a b, Eval Δ (g ∘ η) α x → Eval Δ (g ∘ η) β a → Eval Δ (g ∘ η) γ b →
      Tree Δ t.slots (g ∘ f) t.reg α x 312 → Tree Δ t.slots (g ∘ f) t.reg β a 312 →
      Tree Δ t.slots (g ∘ f) t.reg γ b 312 → Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f q) (d+2^225+2^225+2^225) := by
  refine withValue (d:=d+2^225+2^225) h.data.A h.regs ok ?_
  intro o Δ g i x nx tx
  refine withValue (d:=d+2^225) (h.data.A.map i) (h.regs.map i) oa ?_
  intro o' Θ g' j a na ta
  let z := Force.comp i j
  refine withValue (d:=d) (h.data.A.map z) (h.regs.map z) ob ?_
  intro o'' Φ g'' r b nb tb
  let z' := Force.comp j r
  exact go (Force.comp z r) (g'' (g' x)) (g'' a) b (nx.map z') (na.map r)
    nb (tx.map z') (ta.map r) tb

private theorem Data.widen (h : Data Γ H t f L R T s l M c v) (u : Pf Γ (.mem x R) (2^225)) :
    Pf Γ (.mem x T) (2^227) := by
  let U := HF.Formula.mem x R
  let e := Force.addContext Γ U
  have A := h.A.map e
  have p := DecoderArithmetic.Difference.trans A.facts.data A.facts.difference
    (AddSeed.pad (num e h.nr) (by decide)) (AddSeed.pad (num e h.sheet.nr) (by decide))
    (AddSeed.pad (AddSeed.get (p:=U) (d:=0) List.mem_cons_self) (by decide))
    (AddSeed.pad (AddSeed.extra U h.lt) (by decide))
  exact pad ((p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u) (by decide)

private theorem prefixTree (h : Frame Γ H t f η mode L R T s l M c v)
    (keyEval : Eval Γ η (key mode) x) (keyTree : Tree Γ t.slots f t.reg (key mode) x 312) :
    ∃ w, Tree Γ t.slots f t.reg (prefixAt mode) w 312 ∧
      ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
        Pf Δ (.mem (g w) (g R)) (2^225) → Pf Δ (.mem (g x) (g T)) (2^227) := by
  cases mode with
  | false => exact ⟨x,keyTree,fun e p => (h.data.map e).widen p⟩
  | true =>
    have a := h.regs 15 le_rfl (by decide)
    refine ⟨η 15,.reg a.1 (AddSeed.pad a.2 (by decide)),?_⟩
    change Eval Γ η (.bin .pair (.var 15) (.var 20)) x at keyEval
    cases keyEval with
    | pair l r _ p =>
      cases l
      cases r
      intro o Δ g e lt
      have z := DecoderArithmetic.Values.carry e p
      rw [Line.rename_pair] at z
      have k := h.map e
      exact pad (Counter.insidePair k.data.A (z.enlarge (by decide) (by decide)) k.data.pair
        lt ((k.target rfl).enlarge (by decide) le_rfl)) (by decide)

theorem execute (r : Rule) (h : Frame Γ H t f η mode L R T s l M c v)
    (ok : checkedAt mode r = true) (valid : Closed Γ H η mode r) :
    Fits Γ (t.view f (test mode r)) (cost r) := by
  induction r generalizing n with
  | both a b left right =>
    rw [Closed] at valid
    rw [checkedAt,Bool.and_eq_true] at ok
    rw [test,cost]
    exact Stage.both (u:=t) (f:=f) (left h ok.1 valid.1) (right h ok.2 valid.2)
  | demand j α β γ rest ih =>
    simp only [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hk,hx,ha,hb⟩,tail⟩ := ok
    rw [Closed] at valid
    rw [test,cost]
    refine Fits.pad (withTriple (d:=max (cost rest) (2^239+24000)+6) h hx ha hb ?_) (by omega)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := (h.map i).data
    refine y.sheet.requireEntry320 (d:=cost rest) y.A y.len y.value y.factor hk
      (tx.raise (by decide)) (ta.raise (by decide)) (tb.raise (by decide))
      hx.avoids ha.avoids hb.avoids ?_
    intro Θ e hit
    have w := Force.comp i e
    exact ih (h.map w) tail
      (valid w x a b (ex.map e) (ea.map e) (eb.map e) hit)
  | output α β =>
    rw [checkedAt,decide_eq_true_eq] at ok
    have hx : Cheap (width mode) (key mode) := by cases mode <;> decide
    have hk : tag mode ≤ 1 := by cases mode <;> decide
    rw [Closed] at valid
    rw [test,cost]
    refine Fits.pad (withTriple (d:=2^239+2^229+50000) h hx ok.1 ok.2 ?_) (by decide)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := (h.map i).data
    obtain ⟨z,tz,inside⟩ := prefixTree (h.map i) ex tx
    have tr : Tree Δ t.slots (g ∘ f) t.reg (.var 14) (g R) 312 :=
      .reg y.radius (AddSeed.pad y.nr (by decide))
    refine Fits.pad (Stage.guard320 (d:=2^239+2^229) y.A tr tz ta tb ?_) (by decide)
    intro m Θ k j lz la lb
    have w := y.map j
    exact w.sheet.writeEntry320 w.A w.window w.limit w.len w.value w.factor hk
      (tx.map j) (ta.map j) (tb.map j) hx.avoids ok.1.avoids ok.2.avoids
      (inside j lz) (w.widen la) (w.widen lb)
      (valid (Force.comp i j) (k x) (k a) (k b) (ex.map j) (ea.map j) (eb.map j))

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
