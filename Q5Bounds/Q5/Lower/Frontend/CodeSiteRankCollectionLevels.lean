import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsReflect

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open GraphKit.Orders (regularF)
open Source.Forcing.Realize (tests)
open Order.Compose (renLevel renReg)
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Y : Fin n}

/-- Downward closure is applied to the level itself. We obtain V as
    its image and need no assertion that its image index is regular. -/
private theorem liftLevel (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hy : Pf Γ (entry (α 5) H Y) 0)
    (u : Hit Γ (full U H) 24) :
    Pf Γ (.mem U H) 128 ∧ Hit Γ (image (α 5) U) 512 := by
  let P := HF.Formula.mem 0 U.succ
  have ll : Pf Γ (Relations.subF U U) 6 :=
    (done (get (Γ:=P :: Γ.map (rename Fin.succ)) (u:=P) (d:=0)
      List.mem_cons_self)).imp.all (of_decide_eq_true rfl)
  have l : Pf Γ (.mem U H) 128 := pad ((u.atSlot U).ap ll).pf (by decide)
  have down : Hit Γ (downward (α 5)) 192 :=
    ⟨carry e (downwardAt _),of_decide_eq_true rfl⟩
  have inH := (((down.atSlot H).atSlot Y).ap hy).atSlot U
  exact ⟨l,(inH.ap l).pad (by decide)⟩

private theorem installLevel (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (hy : Pf Γ (entry (α 5) H Y) 0)
    (c : Pf Γ (closedF H) 48)
    (m : Pf Γ (.mem (α 9) t) 24) (b : CheckRank.Frame Γ t U)
    (sub : Hit Γ (full U H) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Levels Δ (f (α 5)) (f L) H U V → Pf Δ .bot d) :
    Pf Γ .bot (max d T+128) := by
  obtain ⟨small,im⟩ := liftLevel e hy sub
  have i := Union.opening im
  have B : Signed.Absolute.Box Γ H T := ⟨b.ground.equality,pad c (by decide),by decide⟩
  have A : Signed.Absolute.Box Γ U T :=
    ⟨b.ground.equality,pad (levelClosed e b) (by decide),by decide⟩
  refine pad (im.elim (p:=.bot) (e:=d) ?_ (of_decide_eq_true rfl)) (by unfold T; omega)
  refine done (go i H.succ U.succ 0 ⟨B.map i,A.map i,
    ⟨Y.succ,pad (carry i hy) (by decide)⟩,pad im.opened.pf (by decide),
    pad (carry i small) (by decide),?_,?_⟩)
  · intro k Θ g j X s
    have w : Hit Θ (full (g U.succ) (g H.succ)) 24 := sub.map (comp i j)
    exact pad ((w.atSlot X).ap s).pf (by decide)
  · intro k Θ g j X s
    have r := comp i j
    exact pad (CheckRank.subsetIn (a.data.low.map r) (b.map r) (carry r m) s) (by decide)

private theorem append {j : Fin n → Fin m} (_ : Force.extend j Γ Δ) (P : HF.Formula m) :
    Force.extend id Δ (P :: Δ) := Force.addContext _ _

private theorem unpackBound (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (hy : Pf Γ (entry (α 5) H Y) 0)
    (h : Pf Γ (binary Source.Forcing.Realize.bound H (α 9)) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Levels Δ (f (α 5)) (f L) H U V → Pf Δ .bot d) :
    Pf Γ .bot (max d T+512) := by
  have t := Hit.mk h (show depth (binary Source.Forcing.Realize.bound H (α 9)) ≤ 430 by
    rw [binary,GraphKit.depth_rename]; exact boundSize.trans (by decide))
  rw [boundShape] at t
  have i := Union.opening t.right
  have r := t.right.opened
  have j := Union.opening r.right.right
  have k := r.right.right.opened
  have ij := comp i j
  let P := regularF (1 : Fin (n+2))
  have l := append ij P
  have f := comp ij l
  have B : CheckRank.Frame _ (1 : Fin (n+2)) 0 :=
    ⟨a.data.low.ground.map f,get List.mem_cons_self,Order.extra P k.left.pf⟩
  have g := installLevel (H:=H.succ.succ) (Y:=Y.succ.succ) (comp e f) (a.map f)
    (carry f hy) (carry f t.left.pf) (carry (comp j l) r.left.pf) B (k.right.under P)
    (fun w => go (comp f w))
  have w := carry j r.right.left.pf
  rw [renReg] at w
  have q := g.inlineProof w
  have u := r.right.right.elim (p:=.bot) (done q) (of_decide_eq_true rfl)
  exact pad (t.right.elim (p:=.bot) (done u) (of_decide_eq_true rfl)) (by unfold T; omega)

theorem withLevels (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Levels Δ (f (α 5)) (f L) H U V → Pf Δ .bot d) :
    Pf Γ .bot (max d (2*T)+T) := by
  have t := reflectAt e a
  have i := Union.opening t
  have p := t.opened
  have j := Union.opening p.left
  have f := comp i j
  have b := carry j p.right.pf
  rw [renBinary] at b
  have z := unpackBound (H:=1) (Y:=0) (comp e f) (a.map f) p.left.opened.pf b
    (fun w => go (comp f w))
  have u := p.left.elim (p:=.bot) (done z) (of_decide_eq_true rfl)
  exact pad (t.elim (p:=.bot) (done u) (of_decide_eq_true rfl)) (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

