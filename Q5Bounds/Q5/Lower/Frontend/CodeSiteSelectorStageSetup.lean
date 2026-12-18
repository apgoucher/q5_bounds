import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStage
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSetup

/-! # The selector stage in the ambient order

Choose a coordinate above an entire family, then a regular height
above the coordinate. Restrict the domain of assignment values to
the low names without changing the order in either test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (regularF coordinateF)
open Order.Compose (Hit Goal done level meet ordOfReg trans renReg renCoord)
open Force (Pf get ap pad carry comp)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.above Union.offer Union.opening
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {κ L B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n}

/-- All the information needed before examining either possible hits
or selector rows. Both stages concern the same family B. -/
structure Window (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (B δ K σ c J S : Fin n) : Prop where
  family : Union.Stage Γ α B δ K
  stage : Union.Stage Γ α B c J
  coord : Pf Γ (coordinateF σ) 0
  lower : Pf Γ (.mem δ σ) 0
  upper : Pf Γ (.mem σ c) 0
  labels : Pf Γ (meet K (α 16) S) 0

theorem Window.map (a : Window Γ α B δ K σ c J S) (e : Force.extend f Γ Δ) :
    Window Δ (f ∘ α) (f B) (f δ) (f K) (f σ) (f c) (f J) (f S) := by
  have i := carry e a.coord
  rw [renCoord] at i
  exact ⟨a.family.map e,a.stage.map e,i,carry e a.lower,carry e a.upper,carry e a.labels⟩

theorem Window.support (a : Window Γ α B δ K σ c J S) :
    Support Γ (targetSite α) (selectionSlots B S σ (α 14) (α 15)) := by
  constructor
  · intro m Δ f e r h
    exact pad h (by decide)
  · intro m Δ f e y h
    have t := Hit.mk (a.map e).labels (of_decide_eq_true rfl)
    have u := (t.atSlot y).left.ap h
    exact pad u.right.pf (by decide)

private theorem withHeight (a : CheckRank.Frame Γ κ L)
    (lim : Pf Γ (Joint.Head.limitAt κ) 0) (hi : Pf Γ (.mem σ κ) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c J, CheckRank.Frame Δ c J → Pf Δ (.mem (f σ) c) 0 →
      Pf Δ (.mem c (f κ)) 24 → Pf Δ .bot d) : Pf Γ .bot (d+2000) := by
  have t := Union.above lim (pad hi (by decide))
  let P := Union.offer σ.succ 0 κ.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  let Q := regularF (0 : Fin (n+1))
  let R := HF.Formula.mem 0 κ.succ
  let Ls := HF.Formula.mem σ.succ 0
  let Θ := Ls :: R :: Q :: Ξ
  have i : Force.extend Fin.succ Γ Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h))))
  have k : Pf Θ R 24 := get (.tail _ List.mem_cons_self)
  have levelAt := ((a.map i).below k).existsLevel
  have j := Union.opening levelAt
  have r := carry j (get (Γ:=Θ) (u:=Q) (d:=24) (.tail _ (.tail _ List.mem_cons_self)))
  rw [renReg] at r
  have frame : CheckRank.Frame _ 1 0 :=
    ⟨a.ground.map (comp i j),r,pad levelAt.opened.pf (by decide)⟩
  have z := go (comp i j) 1 0 frame (carry j (get (u:=Ls) List.mem_cons_self)) (carry j k)
  have q := levelAt.elim (p:=.bot) (done z) (of_decide_eq_true rfl)
  have p := ((q.inlineProof (Order.extra R (Order.extra Q t.opened.left.pf))).inlineProof
    (Order.extra Q t.opened.right.left.pf)).inlineProof t.opened.right.right.pf
  exact pad (t.elim (p:=.bot) (done p) (of_decide_eq_true rfl)) (by omega)

private theorem atHeight (a : Universe Γ α U W M) (old : Union.Stage Γ α B δ K)
    (co : Pf Γ (coordinateF σ) 0) (lo : Pf Γ (.mem δ σ) 0)
    (fr : CheckRank.Frame Γ c J) (hi : Pf Γ (.mem σ c) 0) (below : Pf Γ (.mem c (α 6)) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, Window Δ (f ∘ α) (f B) (f δ) (f K) (f σ) (f c) (f J) S → Pf Δ .bot d) :
    Pf Γ .bot (d+2^125) := by
  have k := trans (ordOfReg fr.reg) hi lo
  let P := HF.Formula.mem δ c
  have i := Force.addContext Γ P
  have t := Joint.Head.levelIn (fr.map i) (c:=δ) (get List.mem_cons_self) (old.low.map i)
  have inside := (Greatest.Permutation.Diagonal.down (fr.map i) t (Order.extra P old.inside)).inlineProof k
  have outer := trans (ordOfReg a.data.high.reg) a.data.rise below
  let R := HF.Formula.mem c (α 11)
  let Q := HF.Formula.mem B J
  let Θ := Q :: R :: Γ
  have j : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have u := old.map j
  have new : Union.Stage Θ α B c J :=
    ⟨fr.map j,carry j below,get (.tail _ List.mem_cons_self),get List.mem_cons_self,
     u.live,u.order,u.pair,u.law,u.zero⟩
  have h := new.low.ground.intersect K (α 16)
  have l := Union.opening h
  have w := comp j l
  have x := carry w co
  rw [renCoord] at x
  have z := go w 0 ⟨old.map w,new.map l,x,carry w lo,carry w hi,h.opened.pf⟩
  have p := h.elim (p:=.bot) (done z) (of_decide_eq_true rfl)
  exact pad ((p.inlineProof (Order.extra R inside)).inlineProof outer) (by omega)

theorem withWindow (paid : closedAtInput coordinateRule.sentence ∈ Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ α U W M) (l : Inside Γ (targetSite α) (α 12) B (57+2^120))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ K σ c J S, Window Δ (f ∘ α) (f B) δ K σ c J S → Pf Δ .bot d) :
    Pf Γ .bot (d+2^243) := by
  have law := BoundedName.receipt e paid
  refine pad (Union.withStage e a l (d:=d+2^130) ?_) (by omega)
  intro m Δ f i δ K old
  refine pad (Union.withOrder (comp e i) old.low.ground.equality (d:=d+2^129) ?_) (by omega)
  intro Ξ j lim _
  have k := comp i j
  have b := a.map k
  refine pad (withCoordinate (law.map k) (ordOfReg b.data.low.reg) lim
    (carry j old.small) (d:=d+2^128) ?_) (by omega)
  intro v Θ g p σ lo hi co
  have z := carry p lim
  rw [Joint.Head.limitAt,Line.rename_comp] at z
  refine pad (withHeight (b.data.low.map p) z hi (d:=d+2^125) ?_) (by omega)
  intro r Φ u w c J frame up below
  have h := comp p w
  have x := carry w co
  rw [renCoord] at x
  have later := old.map (comp (f:=id) (g:=u ∘ g) j h)
  refine atHeight (b.map h) later x (carry w lo) frame up below ?_
  intro s Λ t y S window
  exact go (comp k (comp h y)) _ _ _ _ _ S window

/-- The two remaining proofs concern density and agreement in this
particular window. The live carrier and domain obligations are supplied
by the intersection used in its construction. -/
def WindowChecks (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ → ∀ {U W M}, Universe Γ α U W M →
    ∀ {B δ K σ c J S}, Window Γ α B δ K σ c J S →
    Support Γ (targetSite α) (selectionSlots B S σ (α 14) (α 15)) →
    Head Γ (targetSite α) (α 12) J B (selectionSlots B S σ (α 14) (α 15))

theorem WindowChecks.setup (checked : WindowChecks Ω)
    (paid : closedAtInput coordinateRule.sentence ∈ Ω) : Setup Ω := by
  intro n Γ α e U W M a B l go
  refine pad (withWindow paid e a l (d:=2^251+96) ?_) (by decide)
  intro m Δ f i δ K σ c J S h
  exact go i c J S σ (f (α 14)) (f (α 15)) h.stage
    (checked (comp e i) (a.map i) h h.support)

open Source.Forcing.Realize.Selector (possibleF indexF indexDepth)
variable {i X p C R D : Fin n}

private theorem actual (C R σ S p X i : Fin n) :
    possible.atRow (indexSlots X p S σ C R) i = possibleF C R σ S p X i := by
  rw [BoundedName.Test.atRow,show possible.code = indexF from rfl,indexF,possibleMap]
  rfl

/-- This is the last conjunct in the selector row. The condition here
is still the original cut, before the successful hit is compressed. -/
def firstAt (C R σ S p X i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ)
    (.imp (possibleF C.succ R.succ σ.succ S.succ p.succ X.succ 0) .bot))

theorem firstAtMap (f : Fin n → Fin m) :
    rename f (firstAt C R σ S p X i) = firstAt (f C) (f R) (f σ) (f S) (f p) (f X) (f i) := by
  simp only [firstAt,rename,possibleMap]
  rfl

private theorem firstOf (co : Pf Γ (coordinateF σ) 0)
    (t : BoundedName.Table Γ possible (indexSlots X p S σ C R) σ D)
    (hi : Pf Γ (.mem i σ) 51) (low : Pf Γ (earlier i D) 0) :
    Pf Γ (firstAt C R σ S p X i) 256 := by
  let P := possibleF C.succ R.succ σ.succ S.succ p.succ X.succ 0
  let Q := HF.Formula.mem 0 i.succ
  let Ξ := P :: Q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Ξ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have t' := t.map e
  rw [indexMap] at t'
  have u := ordOfReg (Order.Compose.regularAt co)
  have l : Pf Ξ Q 0 := get (.tail _ List.mem_cons_self)
  have j := trans (s:=σ.succ) (t:=i.succ) (x:=0) (carry e u) (carry e hi) l
  have a : Pf Ξ (possible.atRow (indexSlots X.succ p.succ S.succ σ.succ C.succ R.succ) 0) 0 :=
    by rw [actual]; exact get List.mem_cons_self
  have b := t'.put j a
  have h := Hit.mk low (of_decide_eq_true rfl)
  have bad := ap (ap ((h.fresh.under Q).under P).pf l) b
  have s : depth P ≤ 160 := by
    unfold P
    rw [←actual,BoundedName.Test.atRow,depth_rename]
    exact indexDepth
  have r : Goal Γ (firstAt C R σ S p X i) 256 :=
    (done bad).imp.imp.all.raise (by decide)
  exact r (by change depth (HF.Formula.all (Q.imp (P.imp .bot))) ≤ 430
              simp only [depth,Q]; omega)

/-- A single initial hit anywhere below the index bound suffices.
The output includes the actual successful witnesses as an existential
and excludes every smaller possible index in the ambient order. -/
theorem withLeast (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω)
    (co : Pf Γ (coordinateF σ) 0)
    (small : Pf Γ (.mem i σ) h) (hit : Pf Γ (possibleF C R σ S p X i) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j, Pf Δ (.mem j (f σ)) 51 →
      Hit Δ (possibleF (f C) (f R) (f σ) (f S) (f p) (f X) j) 51 →
      Pf Δ (firstAt (f C) (f R) (f σ) (f S) (f p) (f X) j) 256 → Pf Δ .bot d) :
    Pf Γ .bot (max h d+160) := by
  have a := BoundedName.receipt e least
  refine pad (withPossible e paid X p S σ C R (d:=max h d+60) ?_) (by omega)
  intro m Δ f k D t
  have u := carry k hit
  rw [possibleMap,←actual] at u
  have r := t.put (carry k small) u
  refine pad (withFirst (a.map k) r (d:=d) ?_) (by omega)
  intro l Ξ g v j ok low
  have tab := t.map v
  rw [indexMap] at tab
  have q := ((tab.atRow j).left.ap ok)
  have b := q.right
  rw [actual] at b
  have c := carry (comp k v) co
  rw [renCoord] at c
  exact go (comp k v) j q.left.pf b (firstOf c tab q.left.pf low)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
