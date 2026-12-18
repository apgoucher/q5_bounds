import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDensity
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetCut

/-! # Cutting a comparison in the two orders supplied by local failure

The right-hand condition is in the later carrier, which is what supplies
the raw row bound used by the order restriction proof. Both the diagonal
and the comparison at the earlier stage use the same cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Projected
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open GraphKit.Orders (cutF regularF relationF limitStage)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (ordList ordLaws)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt orderTheory)
open Order.Compose (renCut)
open Order.Compose.Joint.Ordinals (writeAt diagonalAt)
open Prepared.Bearing.HeadSite
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Order.Compose.Joint.Ordinals.readEntry from Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
open private GraphCollect.Assemble.Gap.Early.Index.DC.First.steps
  GraphCollect.Assemble.Gap.Early.Index.DC.First.base
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w W : Site n} {κ δ F z v y q C B : Fin n}

private theorem shared (A : SiteAt Γ C B κ) (p : HF.Formula 0)
    (hp : p ∈ ordList) : Order.closed n p ∈ Γ := by
  obtain ⟨f,e⟩ := A.ground
  have a := e _ (List.mem_map_of_mem (f:=Order.closed 7) hp)
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin 7) =
    Fin.elim0 from funext fun i => i.elim0] at a
  exact a

theorem siteGround (A : SiteAt Γ C B κ) : Order.Compose.Ground Γ := by
  have eq : Order.EqEnv Γ := by
    constructor
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  exact ⟨eq,shared A _ (.head _),Order.Compose.levelsOf (shared A _ (.tail _ (.tail _ (.head _))))⟩

theorem regular (A : SiteAt Γ C B κ) : Pf Γ (regularF κ) 512 := by
  have l := A.limit
  have sz : depth limitStage ≤ 1000 := by decide +kernel
  rw [GraphKit.Premise.atIndex,limitStage,Line.rename_and] at l
  exact pad (l.left (GraphCollect.Assemble.Gap.capGap (by
    rw [← Line.rename_and,depth_rename]; exact sz))) (by decide)

private theorem decoded (A : SiteAt Γ C B δ) (h : Pf Γ (entry B y z) 0) :
    Pf Γ (relationF δ y z) (2^230+147) := by
  have a : Order.Inputs ordLaws Γ δ := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => δ) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun j => j.elim0]
    exact shared A q hq
  exact Order.Compose.Joint.Ordinals.readEntry (s:=δ) (R:=B) (d:=y) (c:=z)
    (GraphCollect.Assemble.Gap.Early.Index.DC.First.steps.rules
      GraphCollect.Assemble.Gap.Early.Index.DC.First.base.equality) a A.order h

theorem cutData (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) : PinBuild.CutData Γ w.carrier W.carrier κ δ :=
  ⟨siteGround a,regular a,regular b,pad lt (by decide),pad a.carrier (by decide),pad b.carrier (by decide)⟩

theorem projectEdge (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) (vz : Pf Γ (Force.valid W z) 0)
    (vv : Pf Γ (Force.valid w v) 512) (yz : Pf Γ (edge W y z) 0)
    (cy : Pf Γ (cutF y κ q) 0) (cz : Pf Γ (cutF z κ v) 0) :
    Pf Γ (edge w q v) (2^231) := by
  let P := relationF δ y z
  have r := decoded b yz
  have hz := PinBuild.rawOfMember (B:=W.carrier) (s:=δ) (p:=z) (pad b.carrier (by decide)) vz
  have s := Five.cutOrder (x:=y) (y:=z) (a:=q) (b:=v)
    ((siteGround a).push P) (Order.extra P (regular a)) (Order.extra P (regular b))
    (Order.extra P lt) (get List.mem_cons_self) (hz.under P)
    (Order.extra P cy) (Order.extra P cz)
  have diag := ap (PinBuild.readCarrier (B:=w.carrier) (s:=κ) (pad a.carrier (by decide)) v).1 vv
  have pair : Order.pairLaw n ∈ Γ := shared a _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact pad (writeAt (D:=w.order) (s:=κ) (p:=q) (q:=v) (d:=2^230+2^160)
    a.order pair (pad (s.inlineProof r) (by decide)) (pad diag (by decide))) (by decide)

open private Pin.existsAt from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

/-- Install both the cut and its comparison at once. Future uses may look
up the two conclusions as hypotheses regardless of their construction cost. -/
private theorem install (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) (vy : Pf Γ (Force.valid W y) 0) (vz : Pf Γ (Force.valid W z) 0)
    (vv : Pf Γ (Force.valid w v) 512) (yz : Pf Γ (edge W y z) 0)
    (cy : Pf Γ (cutF y κ q) 0) (cz : Pf Γ (cutF z κ v) 0)
    (go : ∀ {Ξ}, Force.extend id Γ Ξ → Pf Ξ (Force.valid w q) 512 →
      Pf Ξ (edge w q v) 512 → Pf Ξ .bot d) : Pf Γ .bot (d+2^232) := by
  have vq := (cutData (w:=w) (W:=W) a b lt).point vy cy
  have link := projectEdge (w:=w) (W:=W) a b lt vz vv yz cy cz
  let A := Force.valid w q
  let B := edge w q v
  have i := comp (Force.addContext Γ A) (Force.addContext (A :: Γ) B)
  have u := go i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((u.inlineProof (Order.extra A link)).inlineProof vq) (by omega)

private theorem atCut (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) (vy : Pf Γ (Force.valid W y) 0) (vz : Pf Γ (Force.valid W z) 0)
    (vv : Pf Γ (Force.valid w v) 512) (yz : Pf Γ (edge W y z) 0)
    (cz : Pf Γ (cutF z κ v) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f v)) 512 →
        Pf Δ (cutF (f y) (f κ) q) 512 → Pf Δ .bot d) : Pf Γ .bot (d+2^233) := by
  have cut := Pin.existsAt (siteGround a) (regular a) (regular b) (pad lt (by decide)) y
  refine pad (Five.Mixing.withCutAt (Q:=.bot) (d:=d+2^232) cut (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j q cy
  have cv := carry j cz
  rw [renCut] at cv
  refine install (w:=w.map f) (W:=W.map f) (a.map j) (b.map j) (carry j lt)
    (carryValid j vy) (carryValid j vz) (carryValid j vv) (carryEdge j yz) cy cv ?_
  intro Ξ k vq qv
  have cy' := carry k cy
  rw [renCut] at cy'
  exact go (comp j k) q vq qv (pad cy' (by decide))

private theorem assumeAt {a : HF.Formula n} (v : Pf Γ a d) (small : depth a ≤ 430)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ a 0 → Pf Δ .bot h) :
    Pf Γ .bot (max d h + 3) := by
  have t := go (Force.addContext Γ a) (get List.mem_cons_self)
  exact (v.cut t).enlarge (by simp only [price,K,depth]; omega) (by omega)

private theorem memberOf {z : Fin n} (s : Pf Γ (Order.Compose.sub F C) d)
    (zF : Pf Γ (.mem z F) 512) : Pf Γ (.mem z C) (max (d+2) 512 + 1) := by
  have u : Pf Γ ((HF.Formula.mem z F).imp (.mem z C)) (d+2) :=
    (s.allE z).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap u zF

/-- The cone may be any subset of the later carrier. There is no
requirement that an arbitrary member already be a projected condition. -/
theorem projects (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) (2^249))
    (sub : Pf Γ (Order.Compose.sub F W.carrier) (2^249)) : Projects Γ w W F κ := by
  intro m Δ f j v z y vv hz cz hy yz e go
  have subset : Pf Δ (Order.Compose.sub (f F) (f W.carrier)) (2^249) := carry j sub
  let u := max (2^249) e
  refine pad (assumeAt (h:=u+2^238) (carry j lt) (of_decide_eq_true rfl) ?_) (by unfold u; omega)
  intro Ξ i l
  refine pad (assumeAt (h:=u+2^237) (carryEdge i yz) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k step
  have j' := comp i k
  refine pad (assumeAt (h:=u+2^236) (memberOf (F:=f F) (C:=f W.carrier)
    (carry j' subset) (carry j' hy)) (of_decide_eq_true rfl) ?_) (by unfold u; omega)
  intro Λ α vy
  have r := comp j' α
  refine pad (assumeAt (h:=u+2^235) (memberOf (F:=f F) (C:=f W.carrier)
    (carry r subset) (carry r hz)) (of_decide_eq_true rfl) ?_) (by unfold u; omega)
  intro Ω β vz
  have s := comp r β
  have c := carry s cz
  rw [renCut] at c
  refine pad (assumeAt (h:=e+2^233) c (Order.Compose.small (GraphKit.Orders.dep_cut ..)) ?_)
    (by unfold u; omega)
  intro Φ χ cut
  have ix := comp s χ
  have jx := comp j ix
  refine atCut (κ:=f κ) (δ:=f δ) (y:=y) (z:=z) (v:=v) (w:=w.map f) (W:=W.map f) (a.map jx) (b.map jx)
    (carry (comp k (comp α (comp β χ))) l) (carry (comp β χ) vy) (carry χ vz)
    (carryValid (w:=w.map f) (f:=id) ix vv) (carryEdge (w:=W.map f) (f:=id) (comp α (comp β χ)) step) cut ?_
  intro o Ψ g η q vq qv cy
  exact go (comp ix η) q vq qv cy (pad (carry (comp (comp β χ) η) vy) (by decide))
    (pad (carry (comp χ η) vz) (by decide))
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Projected
end
