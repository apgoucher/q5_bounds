import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionState

/-! # Implication and universal comparison on old names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

theorem eqTr (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (i j : Fin r) :
    tr w p σ (.eq i j) = eqAt w p (σ i) (σ j) := by unfold eqAt tr; rfl

attribute [local irreducible] memAt eqAt

theorem upBot : Up (.bot : HF.Formula r) 512 := by
  intro n Γ α D S p c σ s pt ns yes
  rw [Union.botAt] at yes ⊢
  exact yes

theorem downBot : Down (.bot : HF.Formula r) 512 := by
  intro n Γ α D S p c σ s pt ns yes
  rw [Union.botAt] at yes ⊢
  exact yes

theorem upMem (i j : Fin r) : Up (.mem i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [atomicAt] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).right.right.ap yes).pf (by decide)

theorem downMem (i j : Fin r) : Down (.mem i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [atomicAt] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).right.left.ap yes).pf (by decide)

theorem upEq (i j : Fin r) : Up (.eq i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [eqTr] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).left.right.ap yes).pf (by decide)

theorem downEq (i j : Fin r) : Down (.eq i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [eqTr] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).left.left.ap yes).pf (by decide)

private theorem earlyJoin (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (vb : Pf Γ (Force.valid (sourceSite α D S) b) 512)
    (vu : Pf Γ (Force.valid (sourceSite α D S) u) 512)
    (ub : Pf Γ (edge (sourceSite α D S) u b) 512)
    (bc : Pf Γ (edge (sourceSite α D S) b c) 512) :
    Pf Γ (edge (sourceSite α D S) u c) (3*T+5) := by
  let P := Force.valid (sourceSite α D S) c
  have i := Force.addContext Γ P
  have r := Force.join (w:=sourceSite α D S) (p:=c) (q:=b) (u:=u) (s.map i).old
    (get List.mem_cons_self) (pad (Order.extra P vb) (by decide))
    (pad (Order.extra P vu) (by decide)) (pad (Order.extra P ub) (by decide))
    (pad (Order.extra P bc) (by decide))
  exact pad (r.inlineProof (s.valid pt)) (by decide)

private theorem earlyDown (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (sm : depth A ≤ 1000)
    (vb : Pf Γ (Force.valid (sourceSite α D S) b) 512)
    (pb : Pf Γ (edge (targetSite α) p b) T)
    (yes : Pf Γ (tr (sourceSite α D S) b σ A) 512) :
    Pf Γ (tr (sourceSite α D S) c σ A) (6*T) := by
  let P := Force.valid (sourceSite α D S) c
  let Q := edge (sourceSite α D S) c b
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have r := Force.down (w:=sourceSite α D S) (p:=b) (q:=c) (s.map i).old
    (sm.trans (by decide)) (pad (carryValid i vb) (by decide))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (carryTr i yes)
  have l := s.project pt (pad vb (by decide)) pb
  exact pad ((r.inlineProof (Order.extra P l)).inlineProof (s.valid pt)) (by unfold T; omega)

/-- A comparison may carry additional hypotheses, such as the upper
listing. Logical rules need the ordinary state and the ability to move
the complete state along a context extension. -/
structure StateFamily where
  frame : ∀ {n}, List (HF.Formula n) → (Fin 19 → Fin n) → Fin n → Fin n → Prop
  base : ∀ {n Γ α D S}, frame (n:=n) Γ α D S → State Γ α D S
  map : ∀ {n m Γ Δ α D S} {f : Fin n → Fin m},
    frame Γ α D S → Force.extend f Γ Δ → frame Δ (f ∘ α) (f D) (f S)

namespace StateFamily
variable (C : StateFamily)
open private Cross.reset from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionState

def Up (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    C.frame Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (sourceSite α D S) c σ A) 512 → Pf Γ (tr (targetSite α) p σ A) d

def Down (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    C.frame Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (targetSite α) p σ A) 512 → Pf Γ (tr (sourceSite α D S) c σ A) d

theorem Up.take (a : Up C A d) (sz : depth A ≤ 1000)
    (s : C.frame Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ A) h) :
    Pf Γ (tr (targetSite α) p σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (sourceSite α D S) c σ A)
  exact Cross.reset sz yes (a (C.map (f:=id) s i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

theorem Down.take (a : Down C A d) (sz : depth A ≤ 1000)
    (s : C.frame Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ A) h) :
    Pf Γ (tr (sourceSite α D S) c σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (targetSite α) p σ A)
  exact Cross.reset sz yes (a (C.map (f:=id) s i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

theorem upBot : Up C (.bot : HF.Formula r) 512 :=
  fun s => Cross.upBot (C.base s)

theorem downBot : Down C (.bot : HF.Formula r) 512 :=
  fun s => Cross.downBot (C.base s)

theorem upImp (a : Down C A d) (b : Up C B h) (sm : depth (A.imp B) ≤ 1000) :
    Up C (A.imp B) (max (max d h) (3*T)+200) := by
  intro n Γ α D S p c σ s pt ns yes
  refine pad (belowI (d:=max (max d h) (3*T)+180) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i q v l x
  let P := tr (targetSite (f ∘ α)) q (f ∘ σ) B
  let Q := P.imp .bot
  have j := Force.addContext Δ Q
  have t : Pf (Q :: Δ) .bot (max (max d h) (3*T)+120) := by
    refine pad (((C.base s).map i |>.map j).cut (p:=q) (d:=max (max d h) (3*T)+20)
      (pad (Order.extra Q v) (by decide)) ?_) (by unfold T; omega)
    intro k Θ g o u qt
    have r := comp j o
    have z := comp i r
    have m := C.map s z
    have f' := (C.base m).restrict (pt.map z) qt (pad (carryEdge r l) (by decide))
    have arg := a m qt (ns.map z) (carryTr r x)
    have old := Force.mp (e:=max d (3*T)) (sm.trans (by decide)) (carryTr z yes)
      (pad ((C.base m).valid qt) (by unfold T; omega)) (pad f' (by unfold T; omega))
      (pad arg (by omega))
    have now := b.take C (by rw [depth] at sm; omega) m qt (ns.map z) old
    have no : Pf (Q :: Δ) Q 0 := get List.mem_cons_self
    have bad := carry o no
    unfold Q P at bad
    rw [rename,tr,Line.Ground.renameTranslate] at bad
    unfold tr at now
    exact pad (ap bad now) (by unfold T; omega)
  apply t.impI.classical.enlarge _ (by omega)
  have sz : depth P ≤ 86+4*depth B := by unfold P tr; exact Line.Ground.depth_bound ..
  rw [depth] at sm
  simp only [Q,price,depth,K]
  omega

private theorem dispute (a : Up C A d) (b' : Down C B h) (sm : depth (A.imp B) ≤ 1000)
    (s : C.frame Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ (A.imp B)) 512)
    (vu : Pf Γ (Force.valid (sourceSite α D S) b) 512)
    (uc : Pf Γ (edge (sourceSite α D S) b c) T)
    (arg : Pf Γ (tr (sourceSite α D S) b σ A) (2*T))
    (no : Pf Γ (tr (sourceSite α D S) b σ (N B)) 512) :
    Pf Γ .bot (max (max d h) (8*T)+180) := by
  let P := tr (sourceSite α D S) b σ A
  have j := Force.addContext Γ P
  have z : Pf (P :: Γ) (tr (sourceSite α D S) b σ A) 512 := get List.mem_cons_self
  have r : Pf (P :: Γ) .bot (max (max d h) (8*T)+160) := by
    refine pad (((C.base s).map j).joint (d:=max (max d h) (8*T)+90) (pt.map j)
      (b:=b) (Order.extra P uc) ?_) (by unfold T; omega)
    intro m Δ f i q v l w
    have ji := comp j i
    refine pad (((C.base s).map ji).cut (d:=max (max d h) (8*T)+40)
      (p:=q) v ?_) (by unfold T; omega)
    intro k Θ g o u qt
    have io := comp i o
    have jo := comp ji o
    have t := C.map s jo
    have sz : depth A ≤ 1000 := by rw [depth] at sm; omega
    have sz' : depth B ≤ 1000 := by rw [depth] at sm; omega
    have x := earlyDown (C.base t) qt sz (carryValid jo vu) (carryEdge o w) (carryTr io z)
    have now := a.take C sz t qt (ns.map jo) x
    have ans := Force.mp (e:=max d (6*T)+3) (sm.trans (by decide)) (carryTr jo yes)
      (pad qt.live (by unfold T; omega)) (pad (carryEdge o l) (by unfold T; omega)) now
    have old := b'.take C sz' t qt (ns.map jo) ans
    have zu := (C.base t).project qt (pad (carryValid jo vu) (by decide)) (carryEdge o w)
    have bad := Force.mp (a:=B) (b:=.bot) (e:=max (max d h) (8*T)+15)
      (by simp only [depth,Force.B]; omega) (carryTr jo no)
      (pad ((C.base t).valid qt) (by unfold T; omega)) (pad zu (by unfold T; omega))
      (pad old (by unfold T; omega))
    rw [Union.botAt] at bad
    exact pad bad (by unfold T; omega)
  apply (arg.cut r).enlarge _ (by unfold T; omega)
  have sz : depth (tr (sourceSite α D S) b σ A) ≤ 86+4*depth A := by
    unfold tr
    exact Line.Ground.depth_bound ..
  rw [depth] at sm
  simp only [K,price,depth]
  omega

theorem downImp (a : Up C A d) (b' : Down C B h) (sm : depth (A.imp B) ≤ 1000) :
    Down C (A.imp B) (max (max d h) (8*T)+82000) := by
  intro n Γ α D S p c σ s pt ns yes
  refine pad (belowI (d:=max (max d h) (8*T)+81900) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i b v l x
  have sb : depth B ≤ 1000 := by rw [depth] at sm; omega
  have sa : depth A ≤ 1000 := by rw [depth] at sm; omega
  refine pad (smallStable ((C.base s).map i).old v sb
    (belowI (d:=max (max d h) (8*T)+200) (by simp only [depth,Force.B]; omega) ?_))
    (by unfold T; omega)
  intro k Θ g j u vu ub no
  rw [Union.botAt]
  have ij := comp i j
  have t := C.map s ij
  have arg := Force.down (C.base t).old (sa.trans (by decide)) (pad (carryValid j v) (by decide))
    (pad vu (by decide)) (pad ub (by decide)) (carryTr j x)
  have uc := earlyJoin (b:=g b) (u:=u) (C.base t) (pt.map ij) (carryValid j v) vu ub (carryEdge j l)
  let P := edge (sourceSite (g ∘ f ∘ α) (g (f D)) (g (f S))) u (g (f c))
  have o := Force.addContext Θ P
  have r := dispute C (b:=u) a b' sm (C.map t o) ((pt.map ij).map o) ((ns.map ij).map o)
    (Order.extra P (carryTr ij yes)) (Order.extra P vu) (get List.mem_cons_self)
    (pad (Order.extra P arg) (by unfold T; omega)) (Order.extra P no)
  exact (uc.cut r).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

theorem downAll {A : HF.Formula (r+1)} (a : Down C A d) (sz : depth (.all A) ≤ 1000) :
    Down C (.all A) (max d (5*T) + 12) := by
  intro n Γ α D S p c σ s pt ns yes
  refine pad (forallI (d:=max d (5*T)+6) (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f i z h
  have l : Pf Δ (.mem z (f S)) T := pad h (by decide)
  have y := Force.allE (sz.trans (by decide)) (carryTr i yes) (((C.base s).map i).live l)
  exact pad (a.take C (by rw [depth] at sz; omega) (C.map s i) (pt.map i)
    ((ns.map i).add l) y) (by unfold T; omega)

theorem Up.raise (a : Up C A d) (l : d ≤ h) : Up C A h :=
  fun s p n v => pad (a s p n v) l

theorem Down.raise (a : Down C A d) (l : d ≤ h) : Down C A h :=
  fun s p n v => pad (a s p n v) l

theorem upNot (a : Down C A d) (sm : depth (N A) ≤ 1000) :
    Up C (N A) (max d (3*T)+200) :=
  Up.raise C (upImp C a (upBot C) sm) (by unfold T;omega)

theorem downNot (a : Up C A d) (sm : depth (N A) ≤ 1000) :
    Down C (N A) (max d (8*T)+82000) :=
  Down.raise C (downImp C a (downBot C) sm) (by unfold T;omega)

theorem upAnd (a : Up C A d) (b : Up C B h) (sm : depth (andF A B) ≤ 1000) :
    Up C (andF A B) (max (max d h) (8*T)+165000) := by
  have sz : depth (N (A.imp (N B))) ≤ 1000 := sm
  simp only [depth] at sz
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upNot C (downImp C a (downNot C b (by simp only [depth]; omega))
    (by simp only [depth]; omega)) sm s pt ns yes) (by unfold T; omega)

theorem downAnd (a : Down C A d) (b : Down C B h) (sm : depth (andF A B) ≤ 1000) :
    Down C (andF A B) (max (max d h) (8*T)+165000) := by
  have sz : depth (N (A.imp (N B))) ≤ 1000 := sm
  simp only [depth] at sz
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downNot C (upImp C a (upNot C b (by simp only [depth]; omega))
    (by simp only [depth]; omega)) sm s pt ns yes) (by unfold T; omega)

theorem upEx {A : HF.Formula (r+1)} (a : Up C A d) (sm : depth (ex A) ≤ 1000) :
    Up C (ex A) (max d (8*T)+83000) := by
  have sz : depth (N (.all (N A))) ≤ 1000 := sm
  simp only [depth] at sz
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upNot C (downAll C (downNot C a (by simp only [depth]; omega))
    (by simp only [depth]; omega)) sm s pt ns yes) (by unfold T; omega)

end StateFamily

private def view : StateFamily := ⟨@State, fun s => s, fun s i => s.map i⟩

theorem upImp (a : Down A d) (b : Up B h) (sm : depth (A.imp B) ≤ 1000) :
    Up (A.imp B) (max (max d h) (3*T)+200) := StateFamily.upImp view a b sm

theorem downImp (a : Up A d) (b' : Down B h) (sm : depth (A.imp B) ≤ 1000) :
    Down (A.imp B) (max (max d h) (8*T)+82000) := StateFamily.downImp view a b' sm

theorem downAll {A : HF.Formula (r+1)} (a : Down A d) (sz : depth (.all A) ≤ 1000) :
    Down (.all A) (max d (5*T) + 12) := StateFamily.downAll view a sz

theorem Up.raise (a : Up A d) (l : d ≤ h) : Up A h := StateFamily.Up.raise view a l

theorem Down.raise (a : Down A d) (l : d ≤ h) : Down A h := StateFamily.Down.raise view a l

theorem upNot (a : Down A d) (sm : depth (N A) ≤ 1000) :
    Up (N A) (max d (3*T)+200) := StateFamily.upNot view a sm

theorem downNot (a : Up A d) (sm : depth (N A) ≤ 1000) :
    Down (N A) (max d (8*T)+82000) := StateFamily.downNot view a sm

theorem upAnd (a : Up A d) (b : Up B h) (sm : depth (andF A B) ≤ 1000) :
    Up (andF A B) (max (max d h) (8*T)+165000) := StateFamily.upAnd view a b sm

theorem downAnd (a : Down A d) (b : Down B h) (sm : depth (andF A B) ≤ 1000) :
    Down (andF A B) (max (max d h) (8*T)+165000) := StateFamily.downAnd view a b sm

theorem upEx {A : HF.Formula (r+1)} (a : Up A d) (sm : depth (ex A) ≤ 1000) :
    Up (ex A) (max d (8*T)+83000) := StateFamily.upEx view a sm

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
