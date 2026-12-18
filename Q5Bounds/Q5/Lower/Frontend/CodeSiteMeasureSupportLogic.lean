import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportLink
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSupport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFinish
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComplete

/-! # Retaining the short-map hypotheses through refinements -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
open Measure.Seed.Support.Pick (args argsMap)

theorem short {P : HF.Formula n} (a : Pf Γ P h) (small : depth P ≤ 1000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ P 512 → Pf Δ .bot d) : Pf Γ .bot (max d h+3) := by
  apply (a.cut (go (Force.addContext Γ P) (get List.mem_cons_self))).enlarge _ (by omega)
  simp only [price,depth,Force.K]
  omega

theorem Given.below (a : Given Γ α ρ p δ g) (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) (T+5))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (edge (targetSite α) q (α 13)) 512 →
      Given Δ α ρ q δ g → Pf Δ .bot d) : Pf Γ .bot (max d (11*T)+12) := by
  have A := Listing.basis c.head.origin
  have v := pad a.live (show 512 ≤ T by decide)
  have w := pad vq (show 512 ≤ T by decide)
  have e := Foundation.chain A c.ready.live v w qp a.pin
  have m : Pf Γ (tr (targetSite α) p (two δ (ρ 1)) (.mem 0 1)) (10*T) := by
    rw [Listing.atomicAt]; exact a.low
  have low := Force.down A.order (by decide) v w qp m
  have law := Force.down A.order (by decide +kernel) v w qp a.law
  have dep : depth (tr (targetSite α) q (three g δ (ρ 3)) (mapOn 0 1 2)) ≤ 1000 := by
    unfold tr
    exact (Line.Ground.depth_bound ..).trans (by decide +kernel)
  refine pad (short (d:=max d (11*T)+8) e (of_decide_eq_true rfl) ?_) (by unfold T; omega)
  intro Δ i pin
  refine pad (short (d:=max d (11*T)+4) (carryTr i low) (by
    unfold tr
    exact (Line.Ground.depth_bound ..).trans (by decide)) ?_)
    (by simp only [depth];unfold T;omega)
  intro Ξ l el
  let il := comp i l
  refine pad (short (d:=d) (carryTr il law) dep ?_) ?_
  · intro Λ j' ej
    rw [Listing.atomicAt] at el
    let ij := comp il j'
    have ee := carryEdge (comp l j') pin
    exact go ij ee ⟨carryValid ij vq,pad ee (by decide),carry ij a.index,carry ij a.graph,
      pad (Foundation.carryMem j' el) (by decide),pad ej (by decide)⟩
  have sm : depth (mapOn (0 : Fin 3) 1 2) ≤ 100 := by decide +kernel
  unfold T;omega

theorem Given.belowIndex (a₀ : Given Γ α ρ q δ g) (c : Frame ps Γ α W M L H t ρ j)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (row : Pf Γ (tr (targetSite α) q (three g i a) (entry 0 1 2)) (10*T)) :
    Pf Γ (memAt (targetSite α) q i (ρ 1)) (60*T) := by
  have A := Listing.basis c.head.origin
  have e := Force.self A.order (pad a₀.live (by decide))
  have h := (a₀.outputs c).2.1
  unfold indexed at h
  have m := Force.allE (by decide +kernel) (Force.allE (by decide +kernel) h ni) na
  have r : Pf Γ (tr (targetSite α) q (Fin.cases a (Fin.cases i (three g δ g)))
      (entry 2 1 0)) (10*T) := by
    rw [show entry (2 : Fin 5) 1 0 = rename (three 2 1 0) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact row
  have iδ := Force.mp (by decide +kernel) m (pad a₀.live (by decide)) (pad e (by decide)) r
  rw [Listing.atomicAt] at iδ
  have trn := Checked.Card.transitiveAt (p:=q) ρ 1 c.head.origin c.head.un
    (pad c.head.left.live (by decide)) (pad c.head.ck (by decide))
    (pad (Order.Compose.ordOfReg c.head.un.data.low.reg) (by decide))
  unfold Q5Bounds.Theory.transitiveFormula at trn
  have low : Pf Γ (tr (targetSite α) q (Fin.cases δ ρ) (.mem 0 2)) (10*T) := by
    rw [Listing.atomicAt]; exact a₀.low
  have v := Force.mp (by decide) (Force.allE (by decide) trn a₀.index)
    (pad a₀.live (by decide)) (pad e (by decide)) low
  have j₀ : Pf Γ (tr (targetSite α) q (Fin.cases i (Fin.cases δ ρ)) (.mem 0 1)) (56*T) := by
    rw [Listing.atomicAt]; exact pad iδ (by decide)
  have y := Force.mp (by decide) (Force.allE (by decide) v ni)
    (pad a₀.live (by decide)) (pad e (by decide)) j₀
  rw [Listing.atomicAt] at y
  exact pad y (by decide)

/-! ## Descending the part of the intersection law used at the seed -/
open Collection.Cross (downImp downMem upMem downEq upImp downEntry upEntry
  Supported supportedEntry upSupported)

private theorem upEvery (x g : Fin r) : Up (every x g) (42*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G := (entry g.succ.succ 1 0).imp (.mem x.succ.succ 0)
  have h₀ : Supported G 0 g.succ.succ 900 :=
    supportedEntry g.succ.succ (.inr rfl) (of_decide_eq_true rfl)
  have h₁ : Supported (.all G) 0 g.succ 906 :=
    Supported.all (i:=0) (l:=g.succ)
      (supportedEntry g.succ.succ (.inl rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have a : Up G (36*T) := Up.raise (upImp (downEntry g.succ.succ 1 0)
    (upMem x.succ.succ 0) (of_decide_eq_true rfl)) (by decide)
  exact pad (upSupported g h₁ (upSupported g.succ h₀ a (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downAccept : Down (accept (0 : Fin 3) 1 2) (43*T) := by
  exact Down.raise (Collection.Cross.downAll (downImp (upMem (r:=4) 0 2)
    (downImp (upEvery 0 3) (downMem 0 1) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide)

theorem downIndexed : Down (indexed (0 : Fin 3) 1) (40*T) := by
  exact Down.raise (Collection.Cross.downAll (Collection.Cross.downAll (downImp (upEntry (r:=5) 2 1 0)
    (downMem 1 3) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

theorem downFunctional : Down (functional (0 : Fin 3)) (40*T) := by
  exact Down.raise (Collection.Cross.downAll (Collection.Cross.downAll (Collection.Cross.downAll (downImp (upEntry (r:=6) 3 2 1)
    (downImp (upEntry 3 2 0) (downEq 1 0) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

/-! ## The chosen intersection and its one-way membership law -/
open Measure (Pr take ap)
open private Measure.Seed.fromSlice from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComplete

def four (C D δ g : Fin n) : Fin 4 → Fin n := Fin.cases C (three D δ g)

theorem fourMap (f : Fin n → Fin m) (C D δ g : Fin n) :
    f ∘ four C D δ g = four (f C) (f D) (f δ) (f g) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem selected {w : Force.Site n} (v : Pf Γ (Force.valid w q) 512)
    (fr : Pf Γ (Select.frozen w C (args D δ g D) test) 0) :
    Pf Γ (tr w q (four C D δ g) (sliced 0 1 2 3)) T := by
  have h := Select.frozenAt (small.trans (by decide)) fr (Force.sameContext Γ) v
  rw [show sliced (0 : Fin 4) 1 2 3 =
    rename (Fin.cases 0 (args 1 2 3 1)) (.all (Select.iffAt test)) from rfl,
    Force.trRename,show four C D δ g ∘ Fin.cases 0 (args 1 2 3 1) =
      Fin.cases C (args D δ g D) from funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad h (by decide)

private def source : List (HF.Formula 4) := [sliced 0 1 2 3]

private theorem sourceSize : ∀ u ∈ source, depth u ≤ 2^220 := by
  simp only [source,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem covers : Pr source (accept 0 1 3) 120 := by
  have h : Pr source (sliced 0 1 2 3) 0 := take List.mem_cons_self
  have t := h.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
  have j := t.right (by decide +kernel)
  let Δ := every 0 4 :: HF.Formula.mem 0 2 :: source.map (rename Fin.succ)
  have e : Pr Δ (every 0 4) 0 := take List.mem_cons_self
  have d : Pr Δ (.mem 0 2) 0 := take (.tail _ List.mem_cons_self)
  have m := e.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
  have i : Pr Δ (inAll 0 3 4) 12 := by
    have y : Pr (HF.Formula.mem 0 4 :: Δ.map (rename Fin.succ))
        (.all (.imp (entry 6 1 0) (.mem 2 0))) 2 := m.weaken (fun _ k => .tail _ k)
    exact y.impI.allI.enlarge (by decide +kernel) (by decide)
  have x := d.andI i (by decide +kernel)
  have c := ap (j.weaken (fun _ k => .tail _ (.tail _ k))) x
  exact c.impI.impI.allI.enlarge (by decide +kernel) (by decide)

theorem split {w : Force.Site n} (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (nc : Pf Γ (named w C) 512) (nd : Pf Γ (named w D) 512)
    (ni : Pf Γ (named w δ) 512) (ng : Pf Γ (named w g) 512)
    (fr : Pf Γ (Select.frozen w C (args D δ g D) test) 0) :
    Pf Γ (tr w q (two C D) (subset 0 1)) (3*T) ∧
    Pf Γ (tr w q (three C D g) (accept 0 1 2)) (3*T) := by
  have h : Bundle.Ready Γ w q (four C D δ g) source (2*T) := by
    refine ⟨⟨fun P hp => ?_⟩,pad vq (by decide),Fin.cases (pad nc (by decide))
      (Fin.cases (pad nd (by decide)) (Fin.cases (pad ni (by decide))
        (Fin.cases (pad ng (by decide)) fun i => i.elim0)))⟩
    obtain rfl := List.mem_singleton.mp hp
    exact pad (selected vq fr) (by decide)
  have src : Pr source (sliced 0 1 2 3) 24 := take List.mem_cons_self
  have a := h.force (Measure.Seed.fromSlice src) le_rfl sourceSize A.order le_rfl
  have b := h.force covers le_rfl sourceSize A.order le_rfl
  rw [show subset (0 : Fin 4) 1 = rename (two 0 1) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at a
  rw [show accept (0 : Fin 4) 1 3 = rename (three 0 1 3) (accept 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at b
  exact ⟨pad a (by decide),pad b (by decide)⟩

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
