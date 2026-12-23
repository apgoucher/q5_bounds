import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollection
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardTest

/-! A graph registered on low names preserves the entries at all pairs
of members of the critical ordinal. The test accepts arbitrary names.
The low listing supplies representatives for both coordinates. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis Listing.lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n} {w : Site n}
  {U W M L H p q r x y z a b R J k l : Fin n}

attribute [local irreducible] Force.tr memAt eqAt Force.checkAt

open private Checked.member from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLow
open private Collection.onRows Collection.carryRows
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollection

theorem smallMember
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nk : Pf Γ (named (targetSite α) k) 512)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x k) 512) :
    Pf Γ (memAt (targetSite α) p x U) (20*T) := by
  have ready : GroundRules.Ready Γ laws := fun a h =>
    BoundedName.receipt e (Funded.checkLowPaid a h) a List.mem_cons_self
  exact Checked.member e u ready ck nk vp m

private theorem rowAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) (g i j : Fin l) :
    tr w p σ (entry g i j) = tr w p (three (σ i) (σ j) (σ g)) Collection.row := by
  change tr w p σ (rename (three i j g) Collection.row) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem stays
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (jump : Collection.Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (ck : Pf Γ (checkAt k (α 6)) 512) (nk : Pf Γ (named (targetSite α) k) 512) :
    Pf Γ (tr (targetSite α) p (three R J k) (unchanged 0 1 2)) (274*T) := by
  unfold unchanged
  refine pad (Decide.forallI (d:=273*T+100) (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ e₁ x nx
  refine Decide.forallI (d:=273*T+94) (by decide) ?_
  intro n₂ Γ₂ f₂ e₂ y ny
  refine Decide.belowI (d:=273*T+84) (by decide) ?_
  intro n₃ Γ₃ f₃ e₃ q vq qp xk
  rw [Listing.atomicAt] at xk
  have a := comp (comp e₁ e₂) e₃
  have hx := smallMember (comp e a) (u.map a) (Decide.carryCheck (f:=f₃ ∘ f₂ ∘ f₁) a ck) (carry a nk) vq xk
  refine Decide.belowI (d:=273*T+74) (by decide) ?_
  intro n₄ Γ₄ f₄ e₄ s vs sq yk
  rw [Listing.atomicAt] at yk
  have b := comp a e₄
  have hy := smallMember (comp e b) (u.map b) (Decide.carryCheck (f:=f₄ ∘ f₃ ∘ f₂ ∘ f₁) b ck) (carry b nk) vs yk
  have hs := Collection.nextEdge (Listing.basis (comp e b)) (carryValid e₄ vq) vs
    (pad (carryValid b vp) (by decide)) sq (carryEdge e₄ qp)
  have ux := Listing.lower (Listing.basis (comp e b)) (carryValid e₄ vq) vs sq (carryMem e₄ hx)
  refine Decide.belowI (d:=273*T+64) (by decide) ?_
  intro n₅ Γ₅ f₅ e₅ t vt ts rel
  rw [rowAt] at rel ⊢
  have c := comp b e₅
  have D := Listing.basis (comp e c)
  have pt := carryValid c vp
  have st := carryValid e₅ vs
  have ht := Collection.nextEdge D st vt (pad pt (by decide)) ts (carryEdge e₅ hs)
  have ux' := Listing.lower D st vt ts (carryMem e₅ ux)
  have uy := Listing.lower D st vt ts (carryMem e₅ hy)
  let X := f₅ (f₄ (f₃ (f₂ x)))
  let Y := f₅ (f₄ (f₃ y))
  let P := memAt (targetSite (f₅ ∘ f₄ ∘ f₃ ∘ f₂ ∘ f₁ ∘ α)) t Y
    (f₅ (f₄ (f₃ (f₂ (f₁ U)))))
  have i := Force.addContext Γ₅ P
  have g := comp c i
  have ans := Collection.onRows (y:=X) (z:=Y) (r:=t)
    (comp e g) (u.map g) (Collection.carryRows jump g)
    (carryValid g vp) (carryValid i vt) (pad (carryEdge i ht) (by decide))
    (carry g nr) (carry g nj) (carry (comp (comp (comp e₂ e₃) e₄) (comp e₅ i)) nx)
    (carry (comp (comp e₃ e₄) (comp e₅ i)) ny)
    (pad (Order.extra P ux') (by decide)) (get List.mem_cons_self)
    (pad (Order.extra P rel) (by decide))
  exact pad (ans.inlineProof uy) (by decide)
open Q5Bounds.Frontend.Source.Forcing.Decoder (four four_map)
open Superhuge (bijective)
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

/-- The first check is local. Its name need not be one of the public slots. -/
def FirstCheck (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (l : Fin n) : Prop :=
  ∃ θ, Pf Γ (entry (α 5) (α 6) θ) 192 ∧ Pf Γ (entry (α 5) θ (α 8)) 192 ∧
    Pf Γ (.mem (α 6) θ) 950 ∧ Pf Γ (.mem θ (α 8)) 1024 ∧ Pf Γ (checkAt l θ) 0

theorem FirstCheck.map {l} (t : FirstCheck Γ α l) (i : Force.extend f Γ Δ) :
    FirstCheck Δ (f ∘ α) (f l) := by
  obtain ⟨θ,j,k,q,r,v⟩ := t
  exact ⟨f θ,carry i j,carry i k,carry i q,carry i r,Decide.carryCheck i v⟩

abbrev bij : HF.Formula 3 := bijective 0 1 2
abbrev out : HF.Formula 4 := lifted 2 1 3 0

/-- The two relevant graph tests are bijectivity and pointwise evaluation.
Only names in the supplied ground levels are passed to the action. -/
def Lift (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {L H}, Universe Γ (Upper.index α L) H W M →
    ∀ p R x k l, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) L R T → Inside Γ (targetSite α) (α 12) x (57+2^120) →
      Pf Γ (named (targetSite α) k) 512 → Pf Γ (checkAt k (α 6)) 512 →
      Pf Γ (named (targetSite α) l) 512 → FirstCheck Γ α l →
      Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ J, Pf Δ (named (targetSite (f ∘ α)) J) 512 →
        Collection.Rows Δ (targetSite (f ∘ α)) (f p) (f (α 12)) (f R) J →
        Pf Δ (tr (targetSite (f ∘ α)) (f p) (three J (f x) (f l)) bij) (280*T) →
        Pf Δ .bot (291*T)) → Pf Γ .bot (309*T)

theorem bijAt {u : Nat} (w : Site n) (p : Fin n) (σ : Fin u → Fin n) (g i j : Fin u) :
    tr w p σ (bijective g i j) = tr w p (three (σ g) (σ i) (σ j)) bij := by
  change tr w p σ (rename (three g i j) bij) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem outAt {u : Nat} (w : Site n) (p : Fin n) (σ : Fin u → Fin n) (a g k l : Fin u) :
    tr w p σ (lifted a g k l) = tr w p (four (σ l) (σ g) (σ a) (σ k)) out := by
  change tr w p σ (rename (four l g a k) out) = _
  rw [Force.trRename,four_map]

private theorem stayAt (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ (unchanged (1 : Fin 4).succ 0 (3 : Fin 4).succ) = tr w p (three (σ 2) (σ 0) (σ 4)) (unchanged 0 1 2) := by
  change tr w p σ (rename (three 2 0 4) (unchanged 0 1 2)) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem give (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (live : Pf Γ (named w J) 512) (b : Pf Γ (tr w p (three J x l) bij) (280*T))
    (rows : Pf Γ (tr w p (three R J k) (unchanged 0 1 2)) (274*T)) :
    Pf Γ (tr w p (four l R x k) out) (286*T) := by
  unfold out lifted ex
  refine pad (Decide.belowI (d:=285*T) (by decide +kernel) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [four_map] at no
  have D := A.map i
  refine pad (Decide.forbid (y:=f J) (d:=281*T+9100) (by decide +kernel) no
    (carry i live) vq (Force.self D.order (pad vq (by decide))) ?_) (by decide)
  refine Decide.both (d:=281*T) D.order vq (by decide +kernel) (by decide) ?_ ?_
  · rw [bijAt]
    have a := carryTr i b
    rw [SetArithmetic.three_map] at a
    exact pad (Collection.advance D (carryValid i vp) vq qp a (by decide +kernel)) (by decide)
  · rw [stayAt]
    have a := carryTr i rows
    rw [SetArithmetic.three_map] at a
    exact pad (Collection.advance D (carryValid i vp) vq qp a (by decide)) (by decide)

theorem onNames (jump : Lift (Funded.inputs ps))
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (2*T))
    (old : Inside Γ (targetSite α) L R T)
    (sm : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nl : Pf Γ (named (targetSite α) l) 512) (cl : FirstCheck Γ α l)
    (b : Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T)) :
    Pf Γ (tr (targetSite α) p (four l R x k) out) (310*T) := by
  let P := tr (targetSite α) p (four l R x k) out
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (309*T) := by
    have h := carryTr i b
    rw [SetArithmetic.three_map] at h
    refine jump (comp e i) (u.map i) (Upper.move hi i) p R x k l
      (carryValid i vp) (carryEdge i pin) (old.map i) (sm.map i) (carry i nk)
      (Decide.carryCheck (f:=id) i ck) (carry i nl) (cl.map i) h ?_
    intro m Δ f j J nj rows bj
    have a := comp i j
    have v := carryValid a vp
    have same := stays (comp e a) (u.map a) rows v (old.map a).live (pad nj (by decide))
      (Decide.carryCheck (f:=f ∘ id) a ck) (carry a nk)
    have yes := give (Listing.basis (comp e a)) v nj bj same
    have denied := carry j no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate,four_map] at denied
    unfold tr at yes
    exact pad (ap denied yes) (by decide)
  apply bad.impI.classical.enlarge _ (by decide)
  have h : depth P ≤ 86 + 4 * depth out := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have s : depth out ≤ 100 := by decide +kernel
  simp only [Q,price,Force.K,depth]
  omega

private theorem extra {ρ η : Fin 3 → Fin n}
    (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (nl : Pf Γ (named w l) 512) (h : Force.Related Γ w p ρ η (2^249)) :
    Force.Related Γ w p (Fin.cases l ρ) (Fin.cases l η) (2^249) := by
  have ll : Pf Γ (eqAt w p l l) (2^249) := pad (ap (A.here.refl p l) vp) (by decide)
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pad nl (by decide)
    · exact h.first j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pad nl (by decide)
    · exact h.second j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ll
    · exact h.go j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ll
    · exact h.back j

theorem onMembers (jump : Lift (Funded.inputs ps))
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u₀ : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (inside : Inside Γ (targetSite α) L z (2^243))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+10))
    (nr : Pf Γ (named (targetSite α) R) 512) (nx : Pf Γ (named (targetSite α) x) 512)
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nl : Pf Γ (named (targetSite α) l) 512) (cl : FirstCheck Γ α l)
    (hr : Pf Γ (memAt (targetSite α) p R z) (311*T))
    (hx : Pf Γ (memAt (targetSite α) p x U) (21*T))
    (all : Pf Γ (tr (targetSite α) p (three R x k) bij) 512) :
    Pf Γ (tr (targetSite α) p (four l R x k) out) (313*T) := by
  let A := Listing.basis e
  refine pad (Decide.smallStable A.order vp (by decide +kernel)
    (Decide.belowI (d:=312*T) (by decide +kernel) ?_)) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [four_map] at no
  refine pad (Foundation.witness (k:=312*T-160) (carryMem i hr) vq qp ?_) (by decide)
  intro k₁ Ξ g j s a vs sq act ra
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
  refine pad (Foundation.witness (k:=312*T-320) (carryMem ij hx)
    (pad vs (by decide)) sp ?_) (by decide)
  intro l₁ Θ h o t b vt ts child xb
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
  have names := Collection.relate C vt (pad (carry io nr) (by decide))
    (pad (carry io nx) (by decide)) (pad (carry io nk) (by decide))
    (pad old'.live (by decide)) (pad sm.live (by decide))
    (pad r (by decide)) (pad xb (by decide))
  have part := carryTr ij all
  rw [SetArithmetic.three_map] at part
  have step := Force.down D.order (by decide +kernel) (pad (carryValid ij vp) (by decide))
    (pad vs (by decide)) sp part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := Collection.advance C vs' vt ts step' (by decide +kernel)
  have arg := Collection.changeSlots C vt names (by decide +kernel) now
  have link := Foundation.chain D (carryValid ij (validAt e))
    (pad (carryValid ij vp) (by decide)) (pad vs (by decide)) sp (carryEdge ij pin)
  have link' := carryEdge o link
  have tp := Collection.nextEdge C vs' vt (carryValid io (validAt e)) ts link'
  have high := Upper.move hi io
  have ans := onNames jump (comp e io) u high vt (pad tp (by decide))
    ⟨pad old'.low (by decide),pad old'.live (by decide)⟩ sm
    (carry io nk) (Decide.carryCheck (f:=h ∘ g ∘ f) io ck) (carry io nl) (cl.map io)
    (pad arg (by decide))
  have rel := extra C vt (carry io nl) names.flip
  have back := rel.transfer (u:=out) C.order C.congruence le_rfl
    (pad vt (by decide)) (by decide +kernel)
  have actual := ap back ans
  have tq := Collection.nextEdge C vs' vt (pad vq' (by decide)) ts sq'
  have neg := carryTr (comp j o) no
  rw [four_map] at neg
  exact pad (Decide.contradict (by decide +kernel) vt tq neg actual) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
