import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjectOrder

/-! # The principal cone of the actual upper condition

Separate from the upper carrier using the edge graph. This single
selection supplies both the initial element of a short history and
the carrier bound used when cutting an arbitrary later refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryValid)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open Order.Compose (sub iffF Hit done)
open GroundRules (Ready Rule)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w W : Site n} {κ δ F z v y : Fin n} {rules : List Rule}

def coneLaw (W : Site n) (v F : Fin n) :=
  HF.Formula.all (iffF (.mem 0 F.succ)
    (andF (Force.valid (W.map Fin.succ) 0) (edge (W.map Fin.succ) 0 v.succ)))

structure Cone (Γ : List (HF.Formula n)) (W : Site n) (v F : Fin n) : Prop where
  law : Pf Γ (coneLaw W v F) 0

namespace Cone

def test : HF.Formula 3 := entry 1 0 2

def rule : Rule := Rule.separate (n:=2) test (by decide) (by decide)

theorem map (L : Cone Γ W v F) (i : Force.extend f Γ Δ) :
    Cone Δ (W.map f) (f v) (f F) := ⟨carry i L.law⟩

theorem read (L : Cone Γ W v F) (z : Fin n) :
    Hit Γ (iffF (.mem z F) (andF (Force.valid W z) (edge W z v))) 2 := by
  have b : Hit Γ (coneLaw W v F) 0 := ⟨L.law, of_decide_eq_true rfl⟩
  unfold coneLaw at b
  exact b.atSlot z

theorem valid (L : Cone Γ W v F) (hz : Pf Γ (.mem z F) d) :
    Pf Γ (Force.valid W z) (d+64) :=
  pad (((L.read z).left.ap hz).left.pf) (by omega)

theorem below (L : Cone Γ W v F) (hz : Pf Γ (.mem z F) d) :
    Pf Γ (edge W z v) (d+64) :=
  pad (((L.read z).left.ap hz).right.pf) (by omega)

theorem subset (L : Cone Γ W v F) : Pf Γ (sub F W.carrier) 512 := by
  have j := Order.added (.mem 0 F.succ) Γ
  have vz := (L.map j).valid (z:=0) (d:=0) (get List.mem_cons_self)
  exact pad ((done vz).imp.all (of_decide_eq_true rfl)) (by decide)

theorem put (L : Cone Γ W v F) (vz : Pf Γ (Force.valid W z) d)
    (zv : Pf Γ (edge W z v) h) : Pf Γ (.mem z F) (max d h+64) := by
  have t := (L.read z).right
  exact pad (ap t.pf (((done vz).leftRight (done zv)) t.assume.size)) (by omega)

theorem start (L : Cone Γ W v F) (O : Force.Preorder Γ W)
    (vv : Pf Γ (Force.valid W v) 512) : Pf Γ (.mem v F) (2^239) :=
  pad (L.put vv (ap (O.refl v) vv)) (by decide)

theorem extend (L : Cone Γ W v F) (O : Force.Preorder Γ W)
    (vv : Pf Γ (Force.valid W v) 512) (hz : Pf Γ (.mem z F) 512)
    (vy : Pf Γ (Force.valid W y) 512) (yz : Pf Γ (edge W y z) d) :
    Pf Γ (.mem y F) (max d (2^239)+1000) := by
  let P := Force.valid W z
  have i := Force.addContext Γ P
  have l := chainJoin (O.map i) (carryValid i vv) (get List.mem_cons_self)
    (carryValid i vy) (Order.extra P yz) (Order.extra P (L.below hz))
  exact pad (L.put vy (l.inlineProof (L.valid hz))) (by omega)

theorem projects (L : Cone Γ W v F) (a : SiteAt Γ w.carrier w.order κ)
    (b : SiteAt Γ W.carrier W.order δ) (lt : Pf Γ (.mem κ δ) (2^249)) :
    Projected.Projects Γ w W F κ :=
  Projected.projects a b lt (pad L.subset (by decide))

private theorem separate (ready : Ready Γ rules) (paid : rule ∈ rules) (W : Site n) (v : Fin n) :
    Pf Γ (ex (coneLaw (W.map Fin.succ) v.succ 0)) 6 := by
  have i : Rule.separate (n:=2) test (by decide) (by decide) ∈ rules := paid
  have h := ready.separate i W.carrier (two W.order v)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,test] at h
  exact h

theorem withCone (ready : Ready Γ rules) (paid : rule ∈ rules)
    (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) (2^249)) (vv : Pf Γ (Force.valid W v) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F, Cone Δ (W.map f) (f v) F → Pf Δ (.mem (f v) F) 0 →
        Projected.Projects Δ (w.map f) (W.map f) F (f κ) → Pf Δ .bot d) :
    Pf Γ .bot (max (2^239) d+128) := by
  let P := coneLaw (W.map Fin.succ) v.succ 0
  have i := Order.added P Γ
  have c : Cone (P :: Γ.map (rename Fin.succ)) (W.map Fin.succ) v.succ 0 :=
    ⟨get List.mem_cons_self⟩
  have init := c.start ((b.pre W.names).map i) (carryValid i vv)
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) (.mem v.succ 0)
  have e := comp i j
  have u := go e 0 (c.map j) (get List.mem_cons_self)
    ((c.map j).projects (w:=w.map Fin.succ) (a.map e) (b.map e) (carry e lt))
  have p : Pf (P :: Γ.map (rename Fin.succ)) .bot (max (2^239) d+3) :=
    (init.cut u).enlarge (of_decide_eq_true rfl) (by omega)
  exact pad ((separate ready paid W v).exE (q:=.bot) p
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

end Cone
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short
end
