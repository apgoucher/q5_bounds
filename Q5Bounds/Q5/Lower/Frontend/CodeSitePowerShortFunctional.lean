import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortRecords
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
/-! The ground graph is functional and its keys lie in the head level. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open HeadForcing.Dependent.Transition (carryHistory refineHistory)
open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open Greatest.Permutation (cite changeTwo pairInj)
namespace MixedHistory.Records
variable {A : QuotientRows.Args n} {K₀ G L k k' J I F x' Y' : Fin n}

/-- Substitution in the recording predicate. The first two slots are
the pair of variables to be identified. -/
private def byValue : HF.Formula 14 :=
  fields ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩ 6 7 8 9 10 11 0 1 12 13

private def byKey : HF.Formula 14 :=
  fields ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩ 6 7 8 9 0 1 10 11 12 13

private def args (A : QuotientRows.Args n) (i v s r j q J Y : Fin n) : Fin 12 → Fin n :=
  Fin.cases A.C (Fin.cases A.R (Fin.cases A.θ (Fin.cases A.w.carrier
    (Fin.cases i (Fin.cases v (Fin.cases s (Fin.cases r (Fin.cases j (three q J Y)))))))))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

private theorem valueSlots (E : Order.EqEnv Γ) (ek : Pf Γ (.eq k' k) 1024)
    (ex' : Pf Γ (.eq x' x) 1024)
    (h : Hit Γ (fields A i v s r j q k' x' J Y) 0) :
    Hit Γ (fields A i v s r j q k x J Y) 14000 := by
  let a := args A i v s r j q J Y
  have h' : Pf Γ (rename (Fin.cases k' (Fin.cases x' a)) byValue) 0 := by
    unfold byValue
    rw [fieldsMap]
    exact h.pf
  have sz : depth byValue ≤ 430 := by decide +kernel
  have z := changeTwo E byValue (sz.trans (by decide)) a ek ex' h'
  have u := (depth_rename (Fin.cases k (Fin.cases x a)) byValue).le.trans sz
  unfold byValue at z u
  rw [fieldsMap] at z u
  exact ⟨pad z (by decide),u⟩

private theorem keySlots (E : Order.EqEnv Γ) (ej : Pf Γ (.eq j' j) 1024)
    (ep : Pf Γ (.eq p q) 1024)
    (h : Hit Γ (fields A i v s r j' p k x J Y) 0) :
    Hit Γ (fields A i v s r j q k x J Y) 14000 := by
  let a := args A i v s r k x J Y
  have h' : Pf Γ (rename (Fin.cases j' (Fin.cases p a)) byKey) 0 := by
    unfold byKey
    rw [fieldsMap]
    exact h.pf
  have sz : depth byKey ≤ 430 := by decide +kernel
  have z := changeTwo E byKey (sz.trans (by decide)) a ej ep h'
  have u := (depth_rename (Fin.cases j (Fin.cases q a)) byKey).le.trans sz
  unfold byKey at z u
  rw [fieldsMap] at z u
  exact ⟨pad z (by decide),u⟩

theorem Table.entryAt (t : Table Γ A i v s K₀ B G) (E : Order.EqEnv Γ)
    (hit : Pf Γ (entry G k x) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r j q J Y, Hit Δ (fields (A.map f) (f i) (f v) (f s) r j q (f k) (f x) J Y) 0 →
      Pf Δ .bot e) : Pf Γ .bot (max 14000 e+640) := by
  unfold entry at hit
  refine pad (Atoms.Equation.openOne (q:=.bot) (e:=max 14000 e+560) hit
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i₀ pair
  have p := Hit.mk pair (of_decide_eq_true rfl)
  refine pad ((t.map i₀).read (d:=max 14000 e+3) (pad p.right.pf (by decide)) ?_) (by omega)
  intro l Ξ g h j q a b J' y law
  have u := comp i₀ h
  have eq := (E.map u)
  have orig : Pf Ξ (op (g k.succ) (g x.succ) (g 0)) 24 := carry h p.left.pf
  have actual := law
  unfold fields at actual
  obtain ⟨ek,ex'⟩ := pairInj eq actual.right.left.pf orig
  have ground := valueSlots eq (pad ek (by decide)) (pad ex' (by decide)) law
  let P := fields (A.map (g ∘ Fin.succ)) (g i.succ) (g v.succ) (g s.succ)
    (g 0) j q (g k.succ) (g x.succ) J' y
  have add := Force.addContext Ξ P
  have z := go (comp u add) (g 0) j q J' y ⟨get List.mem_cons_self,ground.size⟩
  exact cite ground.pf (ground.size.trans (by decide)) (of_decide_eq_true rfl) z

private theorem sameHead (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (l : Hit Γ (fields A i v s r j q k x J Y) 0)
    (r' : Hit Γ (fields A i v s h j q k y I F) 0) :
    Pf Γ (.eq x y) (2^247+3000) := by
  unfold fields at l r'
  have p := l.right.right.right
  have vq : Pf Γ (Force.valid A.head q) 512 := pad p.left.pf (by decide)
  have law := refineHistory R.O vv vq (pad p.right.left.pf (by decide)) hist
  have l₁ := p.right.right.right
  have l₂ := r'.right.right.right.right.right.right
  exact agree R same vq (pad law (by decide))
    (pad l₁.left.pf (by decide)) (pad l₂.left.pf (by decide))
    (pad l₁.right.left.pf (by decide)) (pad l₂.right.left.pf (by decide))
    (pad l₁.right.right.pf (by decide)) (pad l₂.right.right.pf (by decide))

private theorem sameValue (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (l : Hit Γ (fields A i v s r j q k x J Y) 0)
    (r' : Hit Γ (fields A i v s h j' p k y I F) 0) :
    Pf Γ (.eq x y) (2^247+3100) := by
  have left := l
  have right := r'
  unfold fields at left right
  obtain ⟨ej,ep⟩ := pairInj R.E right.left.pf left.left.pf
  have g := keySlots R.E (pad ej (by decide)) (pad ep (by decide)) r'
  let P := fields A i v s h j q k y I F
  have u := Force.addContext Γ P
  have ans := sameHead (A:=A) (R.map u) (sameMap u same) (carryValid u vv)
    (carryHistory u hist) (l.under P) (h:=h) (y:=y) (I:=I) (F:=F)
    ⟨get List.mem_cons_self,g.size⟩
  exact pad (cite g.pf (g.size.trans (by decide)) (of_decide_eq_true rfl) ans) (by decide)

theorem Table.unique (t : Table Γ A i v s K₀ B G) (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (first : Pf Γ (entry G k x) 0) (second : Pf Γ (entry G k y) 0) :
    Pf Γ (.eq x y) (2^247+5000) := by
  let P := (HF.Formula.eq x y).imp .bot
  have add := Force.addContext Γ P
  have ans : Pf (P :: Γ) .bot (2^247+4900) := by
    refine pad ((t.map add).entryAt (e:=2^247+4200) (R.E.map add)
      (k:=k) (x:=x) (pad (Order.extra P first) (by decide)) ?_) (by decide)
    intro m Δ f l r j q J Y left
    have i := comp add l
    have right : Pf Δ (entry (f G) (f k) (f y)) 0 := carry i second
    refine pad ((t.map i).entryAt (e:=2^247+3500) (R.E.map i)
      (pad right (by decide)) ?_) (by decide)
    intro o Ξ g u b j' p I F recd
    have all := comp i u
    have left' := left.map u
    rw [fieldsMap] at left'
    have yes := sameValue (A:=A.map (g ∘ f)) (R.map all) (sameMap all same)
      (carryValid all vv) (carryHistory all hist) left' recd
    have no : Pf Ξ ((HF.Formula.eq (g (f x)) (g (f y))).imp .bot) 0 :=
      get (comp l u _ List.mem_cons_self)
    exact pad (ap no yes) (by decide)
  apply ans.impI.classical.enlarge _ (by decide)
  exact of_decide_eq_true rfl

theorem Table.functional (t : Table Γ A i v s K₀ B G) (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247)) :
    Pf Γ (VonNeumannArithmetic.functional G) (2^247+5200) := by
  let P := entry G.succ.succ.succ 2 1
  let Q := entry G.succ.succ.succ 2 0
  have i := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have j := comp i (comp (Force.addContext _ P) (Force.addContext _ Q))
  have z := (t.map j).unique (R.map j) (sameMap j same)
    (carryValid j vv) (carryHistory j hist) (k:=2) (x:=1) (y:=0)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (((done z).imp.imp.all.all.all) (of_decide_eq_true rfl)) (by decide)

open Order.Compose (inOfMem memOfIn renBounded ordOfReg)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open private Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Symmetry.Image.atIndices from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

private theorem smallPair (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) (2^120)) (k : Pf Γ (.mem r L) (2^120))
    (o : Pf Γ (op t r j) 48) :
    Pf Γ (.mem j L) (2^125) := by
  let P := andF (.mem 0 c.succ) (bounded t.succ 0)
  let Q := andF (.mem 0 c.succ.succ) (bounded r.succ.succ 0)
  have i := Order.added P Γ
  have f := Order.added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i f
  have left := (a.values.character t).left.ap l
  have right := ((a.map i).values.character r.succ).left.ap (carry i k)
  have p := carry f left.opened.right.pf
  rw [renBounded] at p
  have h := Symmetry.Image.atIndices (x:=x.succ.succ) (j:=j.succ.succ)
    (a.map g) (Graph.carryPair g pair) (carry g e)
    (carry f left.opened.left.pf) right.opened.left.pf p right.opened.right.pf
    (carry g o)
  have y := right.elim (p:=.mem j.succ L.succ) (done h) (of_decide_eq_true rfl)
  exact pad (left.elim (p:=.mem j L) (done y) (of_decide_eq_true rfl)) (by decide)

theorem keyRank (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (hi : Pf Γ (.mem i σ) 24 ∨ i = σ)
    (f : Hit Γ (fields ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s r j q k x J Y) 0) :
    Pf Γ (inLevelF k θ) (2^140) := by
  unfold fields at f
  have atI : Pf Γ (.mem j i) 72 := f.right.right.left.pf
  have atσ : Pf Γ (.mem j σ) 110 := by
    rcases hi with h | h
    · exact pad (Order.Compose.trans a.ordinal h atI) (by decide)
    · exact h ▸ pad atI (by decide)
  have lo := a.zone.lo
  have jθ := Order.Compose.trans (ordOfReg lo.reg) a.slice.below atσ
  have mj := memOfIn lo.layer.unif lo.lev (lo.layer.contains jθ)
  let P := HF.Formula.mem q C
  have hq : Pf Γ P 96 := f.right.right.right.left.pf
  have rank := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=q)
    (pad (Order.extra P a.slice.choice.carrier) (by decide)) (get List.mem_cons_self)
  have mq := memOfIn lo.layer.unif lo.lev (rank.inlineProof hq)
  have pair : Pf Γ (op j q k) 24 := f.left.pf
  have mk : Pf Γ (.mem k H) (2^125+48) := by
    refine Atoms.Equation.openOne (q:=.mem k H) (e:=2^125) a.paid.zero
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
    intro Δ l e
    have po : Pf Δ (op j.succ q.succ k.succ) 24 := carry l pair
    exact smallPair (lo.map l) (Decide.Graph.carryPair l a.zone.pair) e
      (pad (carry l mj) (by decide)) (pad (carry l mq) (by decide)) (pad po (by decide))
  exact pad (inOfMem lo.lev mk) (by decide)

end MixedHistory.Records

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
