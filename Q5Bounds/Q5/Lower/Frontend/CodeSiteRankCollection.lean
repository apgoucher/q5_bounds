import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFive
import Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution

/-! # The two bounded tests on concrete names

Only the relation needs a representative in the upper level. The input
and all its elements are represented already at the critical level. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K Site named get ap pad carry comp carryValid carryEdge carryTr tr edge N)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Tag (collectionF collectOn)
open private basis lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {w : Site n}
  {U W M L H p q t r x y z a b R u v : Fin n}
attribute [local irreducible] Force.tr memAt eqAt

def total : HF.Formula 3 := collectOn 0 1 2
def bound : HF.Formula 3 := ex (andF (.mem 0 3) (collectOn 1 2 0))

/-- The local goal after replacing both arguments by ground names. -/
def OnNames (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {L H}, Universe Γ (Upper.index α L) H W M →
    ∀ p R x, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) L R T →
      Inside Γ (targetSite α) (α 12) x (57+2^120) →
      Pf Γ (tr (targetSite α) p (three R x U) total) (33*T) →
      Pf Γ (tr (targetSite α) p (three R x U) bound) (310*T)

theorem nextEdge (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : Pf Γ (Force.valid w q) 512) (b : Pf Γ (Force.valid w r) T)
    (link : Pf Γ (edge w q p) 512) (h : Pf Γ (edge w p r) d) : Pf Γ (edge w q r) (max T d + 5) := by
  exact pad (Foundation.chain A b (pad v (by decide)) (pad s (by decide)) link h)
    (by unfold T;omega)

theorem advance {P : HF.Formula 3} (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (s : Pf Γ (Force.valid w q) 512)
    (link : Pf Γ (edge w q p) 512) (h : Pf Γ (tr w p (three R x U) P) d)
    (sm : depth P ≤ 100) : Pf Γ (tr w q (three R x U) P) (max d T+1000) := by
  exact pad (Force.down A.order (sm.trans (by decide)) (pad v (by decide))
    (pad s (by decide)) (pad link (by decide)) h) (by omega)

theorem relate (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (named w R) T) (m : Pf Γ (named w x) T) (nU : Pf Γ (named w U) T)
    (l' : Pf Γ (named w a) T) (m' : Pf Γ (named w b) T)
    (one : Pf Γ (eqAt w p R a) (2*T)) (two' : Pf Γ (eqAt w p x b) (2*T)) :
    Force.Related Γ w p (three R x U) (three a b U) (2^249) := by
  apply Force.Congruence.relate A.congruence (pad v (by decide))
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact pad l (by decide)
    · exact pad m (by decide)
    · exact pad nU (by decide)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact pad l' (by decide)
    · exact pad m' (by decide)
    · exact pad nU (by decide)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact pad one (by decide)
    · exact pad two' (by decide)
    · exact pad (ap (A.here.refl p U) v) (by decide)

theorem changeSlots {σ τ : Fin 3 → Fin n} {P : HF.Formula 3}
    (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (h : Force.Related Γ w p σ τ (2^249)) (sz : depth P ≤ 100)
    (yes : Pf Γ (tr w p σ P) d) : Pf Γ (tr w p τ P) (max (32*T+5000) d + 1) := by
  have r := h.transfer A.order A.congruence le_rfl (pad v (by decide)) (sz.trans (by decide))
  exact pad (ap r yes) (by unfold T;omega)
theorem onMembers (jump : OnNames Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u₀ : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (inside : Inside Γ (targetSite α) L z (2^243))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+10))
    (nr : Pf Γ (named (targetSite α) R) 512) (nx : Pf Γ (named (targetSite α) x) 512)
    (hr : Pf Γ (memAt (targetSite α) p R z) (50*T))
    (hx : Pf Γ (memAt (targetSite α) p x U) (2*T))
    (all : Pf Γ (tr (targetSite α) p (three R x U) total) 512) :
    Pf Γ (tr (targetSite α) p (three R x U) bound) (312*T) := by
  let A := basis e
  refine pad (Decide.smallStable A.order vp (by decide)
    (Decide.belowI (d:=311*T) (by decide) ?_)) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=311*T-160) (carryMem i hr) vq qp ?_) (by decide)
  intro k Ξ g j s a vs sq act ra
  have ij := comp i j
  have D := A.map ij
  have hi' := Upper.move hi ij
  have old : Inside Ξ (targetSite (g ∘ f ∘ α)) (g (f L)) a (2^243+2^121) :=
    (inside.map ij).child hi'.data act
  have vqj := carryValid j vq
  have linkj := carryEdge j qp
  have sp := Force.join D.order (pad (carryValid ij vp) (by decide))
    (pad vqj (by decide)) (pad vs (by decide))
    (pad sq (by decide)) (pad linkj (by decide))
  refine pad (Foundation.witness (k:=311*T-320) (carryMem ij hx)
    (pad vs (by decide)) sp ?_) (by decide)
  intro l Θ h o t b vt ts child xb
  have io := comp ij o
  have C := A.map io
  have vs' := carryValid o vs
  have sq' := carryEdge o sq
  have vq' := carryValid (comp j o) vq
  have old' := old.map o
  have u := u₀.map io
  have sm := u.read child
  have ra' := carryEq o ra
  have r := C.lowerEq vs' vt ts ra'
  have names := relate C vt (pad (carry io nr) (by decide)) (pad (carry io nx) (by decide))
    (pad u.name (by decide)) (pad old'.live (by decide)) (pad sm.live (by decide))
    (pad r (by decide)) (pad xb (by decide))
  have part := carryTr ij all
  rw [SetArithmetic.three_map] at part
  have step := Force.down D.order (by decide) (pad (carryValid ij vp) (by decide))
    (pad vs (by decide)) sp part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := advance C vs' vt ts step' (by decide)
  have arg := changeSlots C vt names (by decide) now
  have link := Foundation.chain D (carryValid ij (validAt e))
    (pad (carryValid ij vp) (by decide)) (pad vs (by decide)) sp (carryEdge ij pin)
  have link' := carryEdge o link
  have tp := nextEdge C vs' vt (carryValid io (validAt e)) ts link'
  have high := Upper.move hi io
  have ans := jump (comp e io) u high t (h a) b vt (pad tp (by decide))
    ⟨pad old'.low (by decide),pad old'.live (by decide)⟩ sm (pad arg (by decide))
  have out := changeSlots C vt names.flip (by decide) ans
  have tq := nextEdge C vs' vt (pad vq' (by decide))
    ts sq'
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  exact pad (Decide.contradict (by decide) vt tq neg out) (by decide)

open private Family.tagSubset from Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private theorem insideUpper (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (lt : Pf Γ (.mem (α 8) (α 9)) 0) : Inside Γ (targetSite α) L U (2^243) := by
  have kl : Pf Γ (.mem (α 6) (α 8)) 950 := carry e (Measure.Seed.Support.groundCardEdge _)
  have ord := Order.Compose.ordOfReg hi.data.low.reg
  have ka := Order.Compose.trans (s:=α 9) ord lt kl
  exact ⟨pad (Decide.CheckRank.subsetIn u.data.low hi.data.low ka (Family.tagSubset u.law)) (by decide),
    pad u.name (by decide)⟩

private theorem subAt (w : Site n) (p : Fin n) (σ : Fin 2 → Fin n) :
    tr w p σ (Superhuge.subset 0 1) = tr w p (two (σ 0) (σ 1)) Power.query := by
  have h : σ = two (σ 0) (σ 1) := funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))
  exact congrArg (fun τ => tr w p τ Power.query) h

private theorem form (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) :
    tr w p σ ((collectOn 1 0 2).imp (ex (andF (.mem 0 3) (collectOn 2 1 0)))) =
    tr w p (three (σ 1) (σ 0) (σ 2)) (total.imp bound) := by
  change tr w p σ (rename (three 1 0 2) (total.imp bound)) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem withPower (jump : OnNames Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (inside : Inside Γ (targetSite α) L z (2^243)) (rows : Power.Rows Γ (targetSite α) U z) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) collectionF) (313*T) := by
  unfold collectionF
  refine pad (Decide.forallI (d:=312*T+36) (by decide) ?_) (by decide)
  intro m Δ f i R nr
  refine Decide.belowI (d:=312*T+26) (by decide) ?_
  intro k Θ g j p vp pin sub
  rw [subAt] at sub
  have a := comp i j
  have A := basis (comp e a)
  have self := pad (ap (A.here.refl p (g (f U))) vp) (show _ ≤ 2^245 by decide)
  have hr := Power.backward (y:=g R) A (rows.map a) vp (carry j nr) self sub
  refine Decide.forallI (d:=312*T+20) (by decide) ?_
  intro l Ξ h o x nx
  refine Decide.belowI (d:=312*T+10) (by decide) ?_
  intro r Λ b s q vq qp hx
  rw [atomicAt] at hx
  rw [form]
  refine Decide.belowI (d:=312*T) (by decide) ?_
  intro r' Λ' c t v vv vq' all
  rw [SetArithmetic.three_map] at all ⊢
  have a' := comp o s
  have j' := comp a' t
  have k' := comp a j'
  have e' := comp e k'
  have D := basis e'
  have v₀ := carryValid j' vp
  have v₁ := carryValid t vq
  have pq := nextEdge D v₁ vv (pad v₀ (by decide)) vq' (carryEdge t qp)
  have vpin := Foundation.chain D (validAt e') (pad v₀ (by decide))
    (pad vv (by decide)) pq (carryEdge j' pin)
  have xU := lower D v₁ vv vq' (carryMem t hx)
  have Rz := lower D v₀ vv pq (carryMem j' hr)
  have high := Upper.move hi k'
  exact onMembers jump e' (u.map k') high (inside.map k') vv
    (pad vpin (by decide)) (carry (comp j j') nr) (carry (comp s t) nx)
    (pad Rz (by decide)) (pad xU (by decide)) all

theorem ofNames {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (jump : OnNames (Funded.inputs ps)) : Test (Funded.inputs ps) collectionF := by
  intro n Γ α e U W M u
  let P := tr (targetSite α) (α 13) (fun _ => U) collectionF
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (315*T) := by
    refine pad (Upper.withListing (d:=314*T) (comp e i) (u.map i) ?_) (by decide)
    intro m Δ f j L H hi lt
    have a := comp i j
    have low := insideUpper (comp e a) (u.map a) hi lt
    refine pad (Upper.allocate (d:=313*T+1) (comp e a) hi
      Funded.powerPaid Funded.recodePaid run low ?_) (by decide)
    intro k Ξ g l J z old _ rows
    have b := comp a l
    have high := Upper.move hi l
    have yes := withPower jump (comp e b) (u.map b) high old rows
    have denied := carry (comp j l) no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at yes
    exact ap denied yes
  apply bad.impI.classical.enlarge _ (by decide)
  have h : depth P ≤ 86 + 4 * depth collectionF := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have s : depth collectionF ≤ 100 := by decide
  simp only [Q,price,Force.K,depth]
  omega

variable {J V : Fin n}

def row : HF.Formula 3 := entry 2 0 1

/-- The forward jump fixes both arguments of the relation. -/
def Rows (Γ : List (HF.Formula n)) (w : Site n) (p L R J : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q y z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2*T) →
      Inside Δ (w.map f) (f L) y (57+2^120) → Inside Δ (w.map f) (f L) z (57+2^120) →
      Pf Δ (tr (w.map f) q (three y z (f R)) row) (34*T) →
      Pf Δ (tr (w.map f) q (three y z (f J)) row) (250*T)

/-- The only backward transfer is the existential statement specifying
the bound. V denotes the image of the listing, J that of the relation. -/
structure Image (Γ : List (HF.Formula n)) (w : Site n) (p L R x U J V : Fin n) : Prop where
  name : Pf Γ (named w J) T
  member : Pf Γ (memAt w p U V) (250*T)
  over : Rows Γ w p L R J
  back : Pf Γ (tr w p (three J x V) bound) (280*T) →
    Pf Γ (tr w p (three R x U) bound) (290*T)

/-- Request images of the two parameters at a common condition. -/
def Lift (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {L H}, Universe Γ (Upper.index α L) H W M →
    ∀ p R x, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) L R T → Inside Γ (targetSite α) (α 12) x (57+2^120) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ J V, Image Δ (targetSite (f ∘ α)) (f p) (f (α 12)) (f R) (f x) (f U) J V →
        Pf Δ .bot (291*T)) → Pf Γ .bot (309*T)

private theorem onRows (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (jump : Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rp : Pf Γ (edge (targetSite α) r p) (T+100))
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (ny : Pf Γ (named (targetSite α) y) 512) (nz : Pf Γ (named (targetSite α) z) 512)
    (hy : Pf Γ (memAt (targetSite α) r y U) (50*T))
    (hz : Pf Γ (memAt (targetSite α) r z U) (2*T))
    (rel : Pf Γ (tr (targetSite α) r (three y z R) row) (2*T)) :
    Pf Γ (tr (targetSite α) r (three y z J) row) (252*T) := by
  let A := basis e
  refine pad (Decide.smallStable A.order vr (by decide)
    (Decide.belowI (d:=251*T) (by decide) ?_)) (by decide)
  intro m Δ f i q vq qr no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=251*T-160) (carryMem i hy) vq qr ?_) (by decide)
  intro k Ξ g j s a vs sq act ya
  have ij := comp i j
  have D := A.map ij
  have old := (u.map ij).read act
  have vqj := carryValid j vq
  have linkj := carryEdge j qr
  have sr := Force.join D.order (pad (carryValid ij vr) (by decide))
    (pad vqj (by decide)) (pad vs (by decide))
    (pad sq (by decide)) (pad linkj (by decide))
  refine pad (Foundation.witness (k:=251*T-320) (carryMem ij hz)
    (pad vs (by decide)) sr ?_) (by decide)
  intro l Θ h o t b vt ts child zb
  have io := comp ij o
  have C := A.map io
  have vs' := carryValid o vs
  have sq' := carryEdge o sq
  have vq' := carryValid (comp j o) vq
  have old' := old.map o
  have sm := (u.map io).read child
  have ya' := carryEq o ya
  have hya := C.lowerEq vs' vt ts ya'
  have names {v : Fin n} (nv : Pf Γ (named (targetSite α) v) T) :=
    relate C vt (pad (carry io ny) (by decide)) (pad (carry io nz) (by decide))
      (carry io nv) (pad old'.live (by decide)) (pad sm.live (by decide))
      (pad hya (by decide)) (pad zb (by decide))
  have part := carryTr ij rel
  rw [SetArithmetic.three_map] at part
  have step := Force.down D.order (by decide) (pad (carryValid ij vr) (by decide))
    (pad vs (by decide)) sr part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := advance C vs' vt ts step' (by decide)
  have arg := changeSlots C vt (names nr) (by decide) now
  have link := Foundation.chain D (pad (carryValid ij vp) (by decide))
    (pad (carryValid ij vr) (by decide)) (pad vs (by decide)) sr (carryEdge ij rp)
  have link' := carryEdge o link
  have tp := nextEdge C vs' vt (pad (carryValid io vp) (by decide)) ts
    link'
  have ans := jump io t (h a) b vt (pad tp (by decide)) old' sm (pad arg (by decide))
  have out := changeSlots C vt (names nj).flip (by decide) ans
  have tq := nextEdge C vs' vt (pad vq' (by decide))
    ts sq'
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  exact pad (Decide.contradict (by decide) vt tq neg out) (by decide)

private def answer : HF.Formula 4 := andF (.mem 0 3) (entry 1 2 0)
private def ask : HF.Formula 3 := ex answer

private theorem cellAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (entry 1 2 0) = tr w p (three (σ 2) (σ 0) (σ 1)) row := by
  change tr w p σ (rename (three 2 0 1) row) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem askAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (ex (andF (.mem 0 (2 : Fin 3).succ.succ) (entry (0 : Fin 3).succ.succ 1 0))) =
    tr w p (three (σ 1) (σ 0) (σ 3)) ask := by
  change tr w p σ (rename (three 1 0 3) ask) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem carryRows (h : Rows Γ w p L R J) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f p) (f L) (f R) (f J) := by
  intro k Ξ g j
  exact h (comp i j)

private theorem send (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (jump : Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) 512)
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (ny : Pf Γ (named (targetSite α) y) 512)
    (hy : Pf Γ (memAt (targetSite α) q y U) (40*T))
    (r : Pf Γ (tr (targetSite α) q (three R y U) ask) (34*T)) :
    Pf Γ (tr (targetSite α) q (three J y U) ask) (255*T) := by
  unfold ask ex at r ⊢
  refine pad (Decide.belowI (d:=254*T+5) (by decide) ?_) (by decide)
  intro m Δ f i s vs sq no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  have r' := carryTr i r
  rw [SetArithmetic.three_map] at r'
  rw [← Union.botAt ((targetSite α).map f) s (three (f R) (f y) (f U))]
  refine pad (Force.mp (a:=.all (N answer)) (b:=.bot) (e:=254*T) (by decide) r' (pad vs (by decide))
    (pad sq (by decide)) ?_) (by decide)
  refine pad (Decide.forallI (d:=253*T+10) (by decide) ?_) (by decide)
  intro k Θ g j z nz
  refine Decide.belowI (d:=253*T) (by decide) ?_
  intro l Ξ h o t vt ts pair
  rw [Union.botAt]
  have a := comp i (comp j o)
  have D := basis (comp e a)
  have vs' := carryValid (comp j o) vs
  have sq' := carryEdge (comp j o) sq
  have tq := nextEdge D vs' vt (pad (carryValid a vq) (by decide)) ts sq'
  have tp := Foundation.chain D (pad (carryValid a vp) (by decide))
    (pad (carryValid a vq) (by decide)) (pad vt (by decide)) tq (carryEdge a qp)
  have yl := lower D (carryValid a vq) vt tq (carryMem a hy)
  unfold answer at pair
  have zl := Decide.firstAt D.order vt (by decide) (by decide) pair
  have row' := Decide.secondAt D.order vt (by decide) (by decide) pair
  rw [atomicAt] at zl
  rw [cellAt] at row'
  have out := onRows (comp e a) (u.map a) (carryRows jump a)
    (carryValid a vp) vt (pad tp (by decide)) (carry a nr) (carry a nj)
    (carry a ny) (carry o nz) (pad yl (by decide)) (pad zl (by decide)) (pad row' (by decide))
  have denied := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at denied
  refine pad (Decide.forbid (u:=answer) (y:=h z) (d:=252*T+9100) (by decide)
    denied (carry o nz) vt ts ?_) (by decide)
  unfold answer
  refine Decide.both (d:=252*T) D.order vt (by decide) (by decide) ?_ ?_
  · rw [atomicAt];exact pad zl (by decide)
  · rw [cellAt];exact out

private theorem cover (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (jump : Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (x₀ : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (r : Pf Γ (tr (targetSite α) p (three R x U) total) (33*T)) :
    Pf Γ (tr (targetSite α) p (three J x U) total) (256*T) := by
  unfold total collectOn at r ⊢
  refine pad (Decide.forallI (d:=255*T+10) (by decide) ?_) (by decide)
  intro m Δ f i y ny
  refine Decide.belowI (d:=255*T) (by decide) ?_
  intro k Θ g j q vq qp yx
  rw [askAt]
  have a := comp i j
  have src := carryTr a r
  rw [SetArithmetic.three_map] at src
  have ny' : Pf Θ (named (targetSite (g ∘ f ∘ α)) (g y)) 512 := carry j ny
  have step := Force.allE (x:=g y) (by decide) src ny'
  rw [atomicAt] at yx
  have yes := Force.mp (by decide) step vq qp (by rw [atomicAt];exact yx)
  rw [askAt] at yes
  have v := carryValid a vp
  let P := memAt (targetSite (g ∘ f ∘ α)) (g (f p)) (g (f x)) (g (f U))
  have b := Force.addContext Θ P
  have ua := u.map a
  have sm := x₀.map a
  have xU := ua.force (comp e a) sm v
  have vb := carryValid b v
  have vqb := carryValid b vq
  have qpb := carryEdge b qp
  have yxb := carryMem b yx
  have ub := ua.map b
  have z := under (x:=g (f x)) (y:=g y) (p:=g (f p)) (s:=q) (comp (comp e a) b) ub
    vb vqb qpb (get List.mem_cons_self) yxb
  exact send (y:=g y) (R:=g (f R)) (J:=g (f J)) (comp e a) ua (carryRows jump a) v vq qp
    (carry a nr) (carry a nj) ny' (pad (z.inlineProof xU) (by decide))
    (pad yes (by decide))

private theorem coverAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (collectOn 1 2 0) = tr w p (three (σ 1) (σ 2) (σ 0)) total := by
  change tr w p σ (rename (three 1 2 0) total) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem useBound (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (nU : Pf Γ (named w U) 0) (uV : Pf Γ (memAt w p U V) (250*T))
    (ans : Pf Γ (tr w p (three J x U) total) (256*T)) :
    Pf Γ (tr w p (three J x V) bound) (280*T) := by
  unfold bound ex
  refine pad (Decide.belowI (d:=259*T) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  have s := carryTr i ans
  rw [SetArithmetic.three_map] at s
  have D := A.map i
  refine pad (Decide.forbid (y:=f U) (d:=257*T+9100) (by decide) no
    (pad (carry i nU) (by decide)) vq (Force.self D.order (pad vq (by decide))) ?_) (by decide)
  refine Decide.both (d:=257*T) D.order vq (by decide) (by decide) ?_ ?_
  · rw [atomicAt]
    exact pad (lower D (carryValid i vp) vq qp (carryMem i uV)) (by decide)
  · rw [coverAt]
    exact pad (advance D (carryValid i vp) vq qp s (by decide)) (by decide)

theorem onNames (images : Lift Ω) : OnNames Ω := by
  intro n Γ α e U W M u L H hi p R x vp pin old sm all
  let P := tr (targetSite α) p (three R x U) bound
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (309*T) := by
    have high := Upper.move hi i
    refine images (comp e i) (u.map i) high p R x
      (carryValid i vp) (carryEdge i pin) (old.map i) (sm.map i) ?_
    intro m Δ f j J V img
    have a := comp i j
    have h := carryTr a all
    rw [SetArithmetic.three_map] at h
    have yes := cover (comp e a) (u.map a) img.over (carryValid a vp)
      (old.map a).live img.name (sm.map a) h
    have ans := img.back (useBound (basis (comp e a)) (carryValid a vp)
      (u.map a).name img.member yes)
    have denied := carry j no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate,SetArithmetic.three_map] at denied
    unfold tr at ans
    exact pad (ap denied ans) (by decide)
  apply bad.impI.classical.enlarge _ (by decide)
  have h : depth P ≤ 86 + 4 * depth bound := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have s : depth bound ≤ 100 := by decide
  simp only [Q,price,Force.K,depth]
  omega

theorem ofLift {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (images : Lift (Funded.inputs ps)) : Test (Funded.inputs ps) collectionF :=
  ofNames run (onNames images)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
