import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjectionRow
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterAccept
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodeActive

/-! # What a positive row guarantees at the current condition
Activation always passes to u. If the condition also strengthens q,
the actual child is a forced member of y there. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

open private Union.Read.down Union.Read.moveChild
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodeActive

def consequence (w : Site n) (q y u t x : Fin n) :=
  andF (Atoms.EqLogic.active w t x u) ((edge w t q).imp (memAt w t x y))

theorem consequenceMap (f : Fin n → Fin m) :
    rename f (consequence w q0 y u t x) =
      consequence (w.map f) (f q0) (f y) (f u) (f t) (f x) := by
  simp only [consequence,Line.rename_and,rename,Atoms.EqLogic.renMem]
  rfl

theorem consequenceSize (w : Site n) (q y u t x : Fin n) :
    depth (consequence w q y u t x) ≤ 100 := by
  have m : depth (memAt w t x y) ≤ 86 := Atoms.Mem.memDepth ..
  have a := activeDepth w t x u
  simp only [consequence,depth_and,depth,Atoms.EqLogic.edgeDepth]
  omega

private theorem atCommon (v : Pf Γ (Force.valid w t) 512) (ts : Pf Γ (edge w t s) 4096)
    (h : Pf Γ (positive w q0 s x y) 24) :
    Pf Γ ((edge w t q0).imp (memAt w t x y)) 4099 := by
  have r := Hit.mk h ((positiveSize ..).trans (by decide))
  unfold positive at r
  have a := r.atSlot t
  simp only [rename,Atoms.EqLogic.renMem] at a
  have b : Hit Γ ((Force.valid w t).imp ((edge w t q0).imp
      ((edge w t s).imp (memAt w t x y)))) 26 := a
  have sz : depth ((edge w t q0).imp (memAt w t x y)) ≤ 430 := by
    have m : depth (memAt w t x y) ≤ 86 := Atoms.Mem.memDepth ..
    rw [depth,Atoms.EqLogic.edgeDepth]; omega
  exact (done (ap (b.ap v).start.pf (Order.extra _ ts))).imp sz

private theorem moveCommon (E : Order.EqEnv Γ) (e : Pf Γ (.eq x b) 600)
    (p : Pf Γ ((edge w t q0).imp (memAt w t x y)) 4099) :
    Pf Γ ((edge w t q0).imp (memAt w t b y)) 4100 := by
  let P := (edge (w.map Fin.succ) t.succ q0.succ).imp
    (memAt (w.map Fin.succ) t.succ 0 y.succ)
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases b id
  have sz : depth P ≤ 100 := by
    have m : depth (memAt (w.map Fin.succ) t.succ 0 y.succ) ≤ 86 := Atoms.Mem.memDepth ..
    unfold P
    rw [depth,Atoms.EqLogic.edgeDepth]; omega
  have c : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 := Fin.cases e fun j => pad (E.refl j) (by decide)
  have m := E.substitute P (sz.trans (by decide)) ρ σ c
  simp only [P,rename,Atoms.EqLogic.renMem] at m
  have a : Pf Γ (((edge w t q0).imp (memAt w t x y)).imp
    ((edge w t q0).imp (memAt w t b y))) (600+69+12*depth P) := m
  exact pad (ap a p) (by omega)

attribute [local irreducible] memAt

private theorem descend (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t a) 24)
    (k : Pf Γ (op x c r) 24) (o : Pf Γ (op b a r) 24)
    (j : Pf Γ (doubleton s s c) 24) (vs : Pf Γ (Force.valid w s) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s x u) 24) (p : Pf Γ (positive w q0 s x y) 24) :
    Pf Γ (consequence w q0 y u t b) (2^240+25) := by
  obtain ⟨i,h⟩ := Union.Read.matchRow E k o
  have l := Union.Read.below E m j h
  have g := Union.Read.moveChild E i (Union.Read.down O vt vs l act)
  have z := moveCommon E i (atCommon vt l p)
  exact ((done g).leftRight (done z)) ((consequenceSize ..).trans (by decide))

attribute [local irreducible] Atoms.EqLogic.active

private theorem Sheet.decode (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t a) 24)
    (o : Pf Γ (op b a r) 24) (l : Pf Γ (.mem r z) 24) :
    Pf Γ (consequence w q0 y u t b) (2^240+537) := by
  have sz := Order.room ((consequenceSize w q0 y u t b).trans (by decide))
  refine h.useRow (Q:=consequence w q0 y u t b) (d:=2^240+25) l sz ?_
  intro k Δ f i x c s ord tag vs _ act p
  rw [consequenceMap]
  exact descend (r:=f r) (x:=x) (a:=f a) (c:=c)
    (E.map i) (O.map i) (carryValid i vt) (carry i m) ord (carry i o) tag vs act p

theorem Sheet.sound (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (a : Pf Γ (Atoms.EqLogic.active w t b z) 512) :
    Hit Γ (consequence w q0 y u t b) (2^240+633) := by
  have v := Hit.mk a ((activeDepth ..).trans (by decide))
  unfold Atoms.EqLogic.active at v
  have j := v.opened.left
  have k := comp (opening v) (opening j)
  have r := (h.map k).decode (a:=Fin.succ 0) (b:=b.succ.succ) (r:=0)
    (E.map k) (O.map k) (carryValid k vt) (carry (opening j) v.opened.right.pf)
    j.opened.left.pf j.opened.right.pf
  have s := j.elim (p:=consequence (w.map Fin.succ) q0.succ y.succ u.succ t.succ b.succ)
    (e:=2^240+537) (by rw [consequenceMap]; exact done r) ((consequenceSize ..).trans (by decide))
  have sz := (consequenceSize w q0 y u t b).trans (by decide : 100 ≤ 430)
  refine ⟨v.elim (e:=2^240+585) ?_ sz,sz⟩
  rw [consequenceMap]
  exact done s

theorem Sheet.cover (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) :
    Pf Γ (coverAt w z u) (2^244) := by
  let W := (w.map Fin.succ).map Fin.succ
  let P := Force.valid W 1
  let A := Atoms.EqLogic.active W 1 0 z.succ.succ
  let Δ := A :: P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    intro e he
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem he)))
  have v : Pf Δ P 512 := get (.tail _ List.mem_cons_self)
  have a : Pf Δ A 512 := get List.mem_cons_self
  have b := (h.map k).sound (t:=1) (b:=0) (E.map k) (O.map k) v a
  unfold consequence at b
  exact pad ((done b.left.pf).imp.imp.all.all ((coverSize ..).trans (by decide))) (by decide)

open Atoms.EqLogic (carryActive)

/-- A single q has to work at every stronger condition and for every
active child. The low deciding condition s may depend on both. -/
def Decision (Γ : List (HF.Formula n)) (w : Site n) (q y u H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r x, Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (edge (w.map f) r (f q)) (2^245) →
      Pf Δ (Atoms.EqLogic.active (w.map f) r x (f u)) 512 →
      Pf Δ (memAt (w.map f) r x (f y)) (2^246+1024) →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ v s, Pf Ξ (Force.valid (w.map (g ∘ f)) v) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) v (g r)) (2^245) →
          Pf Ξ (.mem s (g (f H))) 0 → Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) v s) 512 →
          Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) s (g x) (g (f u))) 512 →
          Pf Ξ (positive (w.map (g ∘ f)) (g (f q)) s (g x) (g (f y))) 512 →
          Pf Ξ .bot (2^246+1024)) → Pf Δ .bot (2^246+2^245)

theorem Decision.map (a : Decision Γ w q0 y u H) (i : Force.extend f Γ Δ) :
    Decision Δ (w.map f) (f q0) (f y) (f u) (f H) := fun j => a (comp i j)

attribute [local semireducible] Atoms.EqLogic.active

theorem Sheet.activate (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (vv : Pf Γ (Force.valid (targetSite α) v) 512)
    (lo : Pf Γ (.mem s H) 0) (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (link : Pf Γ (edge (targetSite α) v s) 512)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) s x u) 512)
    (pos : Pf Γ (positive (targetSite α) q0 s x y) 512) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) v x z) (2^243) := by
  let P := HF.Formula.mem x H
  have i := Force.addContext Γ P
  have low := Activity.child st.low st.inside act
  have live := NameChild.ofActive (w:=targetSite α) (x:=u) (p:=s) (y:=x)
    un.data.high.ground (Order.Compose.ordOfReg un.data.high.reg) un.data.names st.live act
  have sz : depth (Atoms.EqLogic.active (targetSite α) v x z) ≤ 430 :=
    (activeDepth ..).trans (by decide)
  refine pad (d:=2^102+(2^241+2^221)) (Deriv.inlineProof (d:=2^241+2^221) ?_ low) (by decide)
  refine Union.makeRow (d:=2^241) (st.map i) (z:=x) (get List.mem_cons_self)
    (Order.extra _ lo) sz ?_
  intro m Δ f j c r tag ord mem
  have k := comp i j
  have positive' := carry k pos
  rw [positiveMap] at positive'
  have ok := (h.map k).put (d:=2^225) (x:=f x) (r:=r) (s:=f s) (c:=c)
    (pad mem (by decide)) (pad ord (by decide)) (pad tag (by decide))
    (pad (carryValid k vs) (by decide)) (pad (carry k live) (by decide))
    (pad (carryActive k act) (by decide)) (pad positive' (by decide))
  have entry := Graph.entryIntro ord ok
  have res := Filter.activateAt (carryValid k vv) (carryValid k vs)
    (pad (carryEdge k link) (by decide)) tag (pad entry (by decide : _ ≤ 2^240+2)) le_rfl
  exact pad res (by decide)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
