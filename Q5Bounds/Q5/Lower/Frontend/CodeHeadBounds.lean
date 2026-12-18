import Q5Bounds.Q5.Lower.Frontend.CodeHeadNormalize

/-! # One ground set of representatives for every history on a product

For a ground index set I and value set X, choose a set B containing
every ordered pair from I × X. Its check V supplies a check for each
such pair. The space of tags for V is H. Every normalized graph then
belongs to the same power set A of H, independently of the condition
and of the input name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt)
open Atoms.EqLogic (eqAt)
open Atoms.Equation (Unions join joinIntro openOne)
open Order.Compose (sub Hit)
open Decide (carryCheck)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.pairMem
  from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
open DecoderArithmetic.Values (closedMap)
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {p I X B V H A i x a r y z : Fin n}

/-- Containment suffices. No separation for exact Cartesian products
is needed to bound a graph. -/
def ProductBound (Γ : List (HF.Formula n)) (I X B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i x r, Pf Δ (.mem i (f I)) 24 → Pf Δ (.mem x (f X)) 24 →
    Pf Δ (ordered i x r) 24 → Pf Δ (.mem r (f B)) 512

theorem ProductBound.map (h : ProductBound Γ I X B) (j : Force.extend f Γ Δ) :
    ProductBound Δ (f I) (f X) (f B) := fun k => h (comp j k)

private theorem product {M L D : Fin n} (E : Order.EqEnv Γ)
    (m : Pf Γ (doubleton I X M) 0) (l : Pf Γ (join M L) 0)
    (d₁ : Pf Γ (pow L D) 0) (d₂ : Pf Γ (pow D B) 0) :
    ProductBound Γ I X B := by
  intro k Ξ g j i x r hi hx o
  have E' := E.map j
  have t : Pf Ξ (doubleton (g I) (g X) (g M)) 48 := pad (carry j m) (by decide)
  have iL := joinIntro (T:=g L) (carry j l) (E'.leftMem t) hi
  have xL := joinIntro (T:=g L) (carry j l) (E'.rightMem t) hx
  exact pad (Hierarchy.FirstHead.pairMem (L:=g L) (A:=g D) (B:=g B)
    E' (carry j d₁) (carry j d₂) ⟨o,of_decide_eq_true rfl⟩ iL xL) (by decide)

theorem withProduct (I X : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B, ProductBound Δ (f I) (f X) B → Pf Δ .bot d) :
    Pf Γ .bot (max 4 d + 192) := by
  refine pad (openOne (e:=max 2 d+144) (Atoms.Equation.makeSet pair I X)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j m
  refine pad (openOne (q:=.bot) (e:=max 2 d+96) ((un.map j).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k l
  refine pad (openOne (q:=.bot) (e:=max 2 d+48)
    (Hierarchy.FirstHead.makePower (closedMap (comp j k) pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ b d₁
  refine pad (openOne (q:=.bot) (e:=d)
    (Hierarchy.FirstHead.makePower (closedMap (comp (comp j k) b) pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Φ c d₂
  have full := comp (comp j k) (comp b c)
  exact go full 0 (product (I:=I.succ.succ.succ.succ) (X:=X.succ.succ.succ.succ)
    (B:=0) (M:=3) (L:=2) (D:=1) (E.map full)
    (carry (comp k (comp b c)) m) (carry (comp b c) l) (carry c d₁) d₂)

structure Bounds (Γ : List (HF.Formula n)) (w : Site n) (I X B V H A : Fin n) : Prop where
  pairs : ProductBound Γ I X B
  checked : Pf Γ (checkAt V B) 0
  tags : Space Γ w V H
  sets : Pf Γ (pow H A) 0

theorem Bounds.map (h : Bounds Γ w I X B V H A) (j : Force.extend f Γ Δ) :
    Bounds Δ (w.map f) (f I) (f X) (f B) (f V) (f H) (f A) :=
  ⟨ProductBound.map h.pairs j, carryCheck j h.checked, Space.map h.tags j, carry j h.sets⟩

theorem withBounds (w : Site n) (I X : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (checks : Checks Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B V H A, Bounds Δ (w.map f) (f I) (f X) B V H A → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+576) := by
  refine pad (withProduct (d:=max 626 d+384) I X E pair un pwr ?_) (by omega)
  intro m Δ f j B dom
  refine pad (withCheck (Q:=.bot) (d:=max 626 d+336) (checks.map j) B
    (of_decide_eq_true rfl) ?_) (by omega)
  intro l Θ g k V ck
  have jk := comp j k
  refine pad (withSpace (d:=max 2 d+48) (w.map (g ∘ f)) V (E.map jk)
    (Decide.Graph.carryPair jk pair) (un.map jk) (closedMap jk pwr) ?_) (by omega)
  intro o Ξ t b H tags
  have jkb := comp jk b
  refine pad (openOne (q:=.bot) (e:=d)
    (Hierarchy.FirstHead.makePower (closedMap jkb pwr) H)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ c pw
  exact go (comp jkb c) (t (g B)).succ (t V).succ H.succ 0
    ⟨ProductBound.map (ProductBound.map (ProductBound.map dom k) b) c,
      carryCheck c (carryCheck b ck), Space.map tags c, pw⟩

theorem Bounds.member (h : Bounds Γ w I X B V H A) (hz : Pf Γ (sub z H) d) :
    Pf Γ (.mem z A) (max 26 d+1) := by
  have t : Hit Γ (Order.Compose.iffF (.mem z A) (sub z H)) 2 :=
    (Hit.mk h.sets (of_decide_eq_true rfl)).atSlot z
  exact pad (ap t.right.pf hz) (by omega)

/-- A graph contained in V at the current head has a ground code in A.
The same bound can be reused after any extension via Bounds.map. -/
theorem Bounds.normalize (h : Bounds Γ w I X B V H A)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (D : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (inc : Pf Γ (F p w.carrier w.order (two y V) (sub 0 1)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f y) (f V) (f H) z →
        Pf Δ (.mem z (f A)) 513 →
        Pf Δ (eqAt (w.map f) (f p) (f y) z) (max d (2^247+2^246)+27) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) := by
  refine Normal.normalize ready paid E O D pair h.tags vp inc ?_
  intro m Δ f j z sheet subz eqz
  exact go j z sheet ((h.map j).member subz) eqz

/-- Open the parent's check graph to obtain the actual child at a
specified pair. Its empty tag activates it at any condition. -/
theorem Bounds.withPair (h : Bounds Γ w I X B V H A) (p : Fin n)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (hi : Pf Γ (.mem i I) 24) (hx : Pf Γ (.mem x X) 24)
    (o : Pf Γ (ordered i x r) 24) (room : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Pf Δ (checkAt a (f r)) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) (f p) a (f V)) 683 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 550 d + 96) := by
  have rB := h.pairs (Force.sameContext Γ) i x r hi hx o
  refine Decide.Graph.withContribution (pad h.checked (by decide)) rB room ?_
  intro m Δ f j a c u
  have z : Pf Δ (ex (empty 0)) 512 := carry j zero
  refine go j a c (Decide.Graph.fromTags (d:=515) (w.map f) (f p) a (f V)
    (Decide.Graph.carryPair j pair) z ?_)
  intro l Θ g k t tag
  exact Decide.Graph.actTag (u:=g a) (z:=g (f V)) (carry k u) tag

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
