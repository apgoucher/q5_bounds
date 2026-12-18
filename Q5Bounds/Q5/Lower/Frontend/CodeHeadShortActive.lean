import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag

/-! # Reading an activated pair from the actual forced relation -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

/-- Replace the last coordinate by the name actually activated at q. -/
private theorem replaceCode (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p z c) 512) (pair : Pf Γ (pairAt w p x y z) (2^241)) :
    Pf Γ (pairAt w p x y c) (2^246) := by
  have refl (a : Fin n) : Pf Γ (eqAt w p a a) (2^245) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (three x y z) (three x y c) (2^245) :=
    ⟨Fin.cases (refl x) (Fin.cases (refl y) (Fin.cases (pad eq (by decide)) fun i => i.elim0)),
      Fin.cases (refl x) (Fin.cases (refl y)
        (Fin.cases (pad (A.symmetry vp eq) (by decide)) fun i => i.elim0))⟩
  have small : depth (ordered (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (same.transfer A vp (by decide) small) pair) (by decide +kernel)

theorem openLink (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (v : Pf Γ (Link w p B x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q c, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) q c (f B)) 512 →
        Pf Δ (pairAt (w.map f) q (f x) (f y) c) (2^246) → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^241))+230) := by
  unfold Link entry at v
  refine pad (openEx (e:=max e (2^241)+200) C.O vp (by decide +kernel) v ?_) (by omega)
  intro m Δ f j q t vq qp val
  have vq' := pad vq (show 0 ≤ 512 by decide)
  refine pad (openBoth (e:=max e (2^241)+170) (a:=ordered (2:Fin 4) 3 0)
    (C.O.map j) vq' .arrow (by decide +kernel) val ?_) (by omega)
  intro k Ξ g i r vr rq pr mem
  have ji := comp j i
  have vr' : Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 := pad vr (by decide)
  have hq := carryValid i vq'
  have rq' : Pf Ξ (edge (w.map (g ∘ f)) r (g q)) (2^239) := rq
  have rp := chainJoin (C.O.map ji) (carryValid ji vp) hq vr' rq' (carry i qp)
  have pp : Pf Ξ (pairAt (w.map (g ∘ f)) r (g (f x)) (g (f y)) (g t)) (2^240) := by
    erw [indexPair (w:=w.map (g ∘ f))] at pr
    exact pr
  have mm : Pf Ξ (memAt (w.map (g ∘ f)) r (g t) (g (f B))) 0 := mem
  have rr := ap ((C.O.map ji).refl r) vr'
  refine pad (Foundation.witness (q:=r) (k:=max e (2^241)+7) mm (pad vr' (by decide)) rr ?_)
    (by omega)
  intro l Θ h k s c vs sr act eq
  have all := comp ji k
  have O := C.O.map all
  have hr := carryValid k vr'
  have rp' := carryEdge (w:=w.map (g ∘ f)) k rp
  have sp := chainJoin O (carryValid all vp) hr vs sr rp'
  have v' := carry k pp
  rw [Inject.pairRename] at v'
  have low := pairBelow O hr vs (pad sr (by decide)) v'
  have yes := replaceCode (C.A.map all) vs eq (pad low (by decide))
  let P := edge (w.map (h ∘ g ∘ f)) s (h (g (f p)))
  have b := Force.addContext Θ P
  have out := go (comp all b) s c (Order.extra P vs) (get List.mem_cons_self)
    (Order.extra P act) (Order.extra P yes)
  apply (sp.cut out).enlarge _ (by omega)
  exact of_decide_eq_true rfl
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

