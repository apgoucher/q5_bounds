import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarBase

/-! # One traversal of the bounded language of closure rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}
variable {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}
    {η : Nat → Fin n}

structure Frame (Γ : List (HF.Formula n)) (W : Fin n) (t : Stage C m) (f : Fin m → Fin n)
    (η : Nat → Fin n) (L R l M c v : Fin n) : Prop where
  A : Base Γ
  sheet : Sheet Γ Root.member (fun _ => W) R l M c v
  window : Window Γ L R l M c
  regs : Regs Γ t f η 18
  limit : t.Limit f L
  radius : Register t f 14 R
  len : Register t f 2 l
  value : Register t f 3 c
  factor : Register t f 4 M

theorem Frame.map (h : Frame Γ W t f η L R l M c v) (e : Force.extend g Γ Δ) :
    Frame Δ (g W) t (g ∘ f) (g ∘ η) (g L) (g R) (g l) (g M) (g c) (g v) :=
  ⟨h.A.map e,h.sheet.map e,h.window.map e,h.regs.map e,h.limit.map g,h.radius.map g,
    h.len.map g,h.value.map g,h.factor.map g⟩

private theorem withTriple (h : Frame Γ W t f η L R l M c v)
    (ok : Cheap 18 α) (oa : Cheap 18 β) (ob : Cheap 18 γ)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
      Force.extend g Γ Δ → ∀ x a b, Eval Δ (g ∘ η) α x → Eval Δ (g ∘ η) β a → Eval Δ (g ∘ η) γ b →
      Tree Δ t.slots (g ∘ f) t.reg α x 312 → Tree Δ t.slots (g ∘ f) t.reg β a 312 →
      Tree Δ t.slots (g ∘ f) t.reg γ b 312 → Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f q) (d+2^225+2^225+2^225) := by
  refine withValue (d:=d+2^225+2^225) h.A h.regs ok ?_
  intro o Δ g i x nx tx
  refine withValue (d:=d+2^225) (h.A.map i) (h.regs.map i) oa ?_
  intro o' Θ g' j a na ta
  let z := Force.comp i j
  refine withValue (d:=d) (h.A.map z) (h.regs.map z) ob ?_
  intro o'' Φ g'' r b nb tb
  let z' := Force.comp j r
  exact go (Force.comp z r) (g'' (g' x)) (g'' a) b (nx.map z') (na.map r)
    nb (tx.map z') (ta.map r) tb

private theorem below (h : Frame Γ W t f η L R l M c v)
    (tx : Tree Γ t.slots f t.reg α x 312) (ta : Tree Γ t.slots f t.reg β a 312)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem x a) 0 → Fits Δ (t.view f q) d) :
    Fits Γ (t.view f (.imp (.lt α β) q)) (max d (2^237)+12) := by
  let r := t.view f (.lt α β)
  let e := Force.addContext Γ r
  let H := HF.Formula.mem x a
  have body := go (Force.addContext Γ H) (get List.mem_cons_self)
  intro sm
  change depth (.imp r (t.view f q)) ≤ 2^245 at sm
  have u := sm
  rw [depth] at u
  have low : Pf (r::Γ) H (2^237) :=
    Tree.readLt320 (t:=t) (f:=f) (h.A.map e) (tx.map e) (ta.map e)
      (get List.mem_cons_self) (by change depth r ≤ _;omega) (by decide) (by decide)
  have act := body.imp (by rw [depth]; unfold H; rw [depth]; omega)
  exact (ap (extra r act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K; omega)) (by omega)

theorem execute {r : TreeRule} (h : Frame Γ W t f η L R l M c v) (ok : r.check)
    (valid : r.stable Γ W η) :
    Fits Γ (t.view f r.render) (2^239 + 2^231*r.cost) := by
  induction r generalizing n with
  | hit k α β γ =>
    rw [TreeRule.check,decide_eq_true_eq] at ok
    obtain ⟨hk,hx,ha,hb⟩ := ok
    rw [TreeRule.render,TreeRule.cost]
    refine Fits.pad (withTriple (d:=2^239+2^229+50000) h hx ha hb ?_) (by decide)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := h.map i
    have r : Tree Δ t.slots (g ∘ f) t.reg (.var 14) (g R) 312 :=
      .reg y.radius (AddSeed.pad y.sheet.nr (by decide))
    refine Fits.pad (Stage.guard320 (d:=2^239+2^229) y.A r tx ta tb ?_) (by decide)
    intro o' Θ g' j lx la lb
    have w := h.map (Force.comp i j)
    have out := valid (Force.comp i j)
    rw [TreeRule.Valid] at out
    have src := out (g' x) (g' a) (g' b) (ex.map j) (ea.map j) (eb.map j)
    exact w.sheet.writeEntry320 w.A w.window w.limit w.len w.value w.factor hk
      (tx.map j) (ta.map j) (tb.map j) hx.avoids ha.avoids hb.avoids lx la lb src
  | seen k α β γ p ih =>
    simp only [TreeRule.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hk,hx,ha,hb⟩,tail⟩ := ok
    rw [TreeRule.render,TreeRule.cost]
    refine Fits.pad (withTriple (d:=2^239+2^231*p.cost+30000) h hx ha hb ?_) (by omega)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := h.map i
    refine Fits.pad (y.sheet.requireEntry320 (d:=2^239+2^231*p.cost)
      y.A y.len y.value y.factor hk (tx.raise (by decide)) (ta.raise (by decide))
      (tb.raise (by decide)) hx.avoids ha.avoids hb.avoids ?_) (by omega)
    intro Θ j hit
    refine ih (y.map j) tail ?_
    intro _ _ g' j'
    let z := Force.comp j j'
    have src := valid (Force.comp i z)
    rw [TreeRule.Valid] at src
    have q := carry j' hit
    rw [entryMap] at q
    exact src (g' x) (g' a) (g' b) (ex.map z) (ea.map z) (eb.map z) q
  | lt α β p ih =>
    simp only [TreeRule.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hx,ha⟩,tail⟩ := ok
    rw [TreeRule.render,TreeRule.cost]
    refine Fits.pad (withValue (d:=2^239+2^231*p.cost+12+2^225) h.A h.regs hx ?_) (by omega)
    intro o Δ g i x ex tx
    refine withValue (d:=2^239+2^231*p.cost+12) (h.A.map i) (h.regs.map i) ha ?_
    intro o' Θ g' j a ea ta
    let y := Force.comp i j
    refine Fits.pad (below (d:=2^239+2^231*p.cost) (h.map y) (tx.map j) ta ?_) (by omega)
    intro Φ k low
    refine ih (h.map (Force.comp y k)) tail ?_
    intro _ _ g'' b
    have src := valid (Force.comp y (Force.comp k b))
    rw [TreeRule.Valid] at src
    exact src (g'' (g' x)) (g'' a) (ex.map (Force.comp j (Force.comp k b)))
      (ea.map (Force.comp k b)) (carry b low)
  | both p q lft rgt =>
    rw [TreeRule.check,Bool.and_eq_true] at ok
    have u := lft h ok.1 (fun e => (show p.Valid _ _ _ ∧ q.Valid _ _ _ by
      simpa only [TreeRule.Valid] using valid e).1)
    have w := rgt h ok.2 (fun e => (show p.Valid _ _ _ ∧ q.Valid _ _ _ by
      simpa only [TreeRule.Valid] using valid e).2)
    rw [TreeRule.render,TreeRule.cost]
    exact (Stage.both (u:=t) (f:=f) (p:=p.render) (q:=q.render) u w).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
end
