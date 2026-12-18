import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTableBase

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open Force (Pf T K get ap pad carry comp named)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (active)
open private Line.rename_and Line.rename_comp Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M G L δ S B x y z t e r p c N : Fin n}

open Decide
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
namespace GraphTable
open BoundedName
variable {Q : HF.Formula n} {C : Fin n} {P : BoundedName.Test 3}
local notation "op" => VonNeumannArithmetic.ordered

theorem openEdge (h : Hit Γ (edgeRow U e N r) 51) (sz : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y z, Pf Δ (Child (f U) x) 24 → Pf Δ (entry (f e) x y) 48 →
      Pf Δ (PairName.pair x y z) 72 → Pf Δ (.mem z (f N)) 96 →
      Pf Δ (Graph.tag z (f r)) 96 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d 51+144) := by
  have j := h.opened
  have k := j.opened
  have u := k.opened
  have i := comp (Union.opening h) (comp (Union.opening j) (Union.opening k))
  have z := go i 2 1 0 u.left.pf u.right.left.pf u.right.right.left.pf
    u.right.right.right.left.pf u.right.right.right.right.pf
  have b := k.elim (p:=rename Fin.succ (rename Fin.succ Q)) (e:=d)
    (by rw [Line.rename_comp,Line.rename_comp]; exact done z)
    (by rw [GraphKit.depth_rename,GraphKit.depth_rename]; exact sz)
  have a := j.elim (p:=rename Fin.succ Q) (done b) ((GraphKit.depth_rename ..).le.trans sz)
  exact pad (h.elim (done a) sz) (by omega)

theorem openImage (h : Hit Γ (imageRow U e N r) 51) (sz : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y, Pf Δ (Child (f U) x) 24 → Pf Δ (entry (f e) x y) 48 →
      Pf Δ (.mem y (f N)) 72 → Pf Δ (Graph.tag y (f r)) 72 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d 51+96) := by
  have j := h.opened
  have u := j.opened
  have i := comp (Union.opening h) (Union.opening j)
  have z := go i 1 0 u.left.pf u.right.left.pf u.right.right.left.pf u.right.right.right.pf
  have b := j.elim (p:=rename Fin.succ Q) (e:=d)
    (by rw [Line.rename_comp]; exact done z) ((GraphKit.depth_rename ..).le.trans sz)
  exact pad (h.elim (done b) sz) (by omega)

/-- Recover the name and the empty condition of the actual ordered row. -/
private theorem clean (E : Order.EqEnv Γ) (C : Fin n) (o : Pf Γ (op x c r) 24)
    (m : Pf Γ (.mem z N) 96) (h : Pf Γ (Graph.tag z r) 96) :
    Pf Γ (Family.entryClauses C N x c) 912 := by
  let P := HF.Formula.mem z N
  let Q := Graph.tag z r
  have v := Family.readTag (u:=z) (S:=N) (t:=r) ((E.push P).push Q) C
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (Order.extra Q (Order.extra P o))
  exact (v.inlineProof (Order.extra P h)).inlineProof m

private theorem legal (E : Order.EqEnv Γ) (C : Fin n) (o : Pf Γ (op x c r) 24)
    (sp : P = edge ∨ P = image) (h : Hit Γ (P.atRow (three U e N) r) 51) :
    Pf Γ (Family.entryClauses C N x c) (2^139) := by
  rcases sp with rfl | rfl
  · rw [edgeAt] at h
    refine pad (openEdge (d:=912) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i a b w _ _ _ l t
    exact clean (x:=f x) (r:=f r) (c:=f c) (E.map i) (f C) (carry i o) l t
  · rw [imageAt] at h
    refine pad (openImage (d:=912) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i a b _ _ l t
    exact clean (N:=f N) (z:=b) (x:=f x) (r:=f r) (c:=f c) (E.map i) (f C)
      (carry i o) (pad l (by decide)) (pad t (by decide))

private theorem allocate (e : Force.extend α (expanded (target (site Ω))) Γ)
    (P : BoundedName.Test 3) (sp : P = edge ∨ P = image) (paid : closedAtInput P.rule.sentence ∈ Ω)
    (un : Universe Γ α B W M) (a : Bounds Γ α S U δ V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (named (targetSite (f ∘ α)) G) 0 →
      Table Δ P (three (f U) (f (α 5)) (f (α 16))) (f V) G →
      Pf Δ .bot d) : Pf Γ .bot (max d T+256) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (withTable (P:=P) (d:=max d T+160) (receipt e paid)
    List.mem_cons_self (three U (α 5) (α 16)) V ?_) (by omega)
  intro m Δ f i G tbl
  have b := un.map i
  have hi := CheckRank.subsetIn (a.frame.map i) b.data.high (carry i a.rise) tbl.subset
  have rows : Live.Rows Δ (targetSite (f ∘ α)) G := by
    refine tbl.live ?_
    intro l Θ g j x c r o h
    rw [SetArithmetic.three_map,SetArithmetic.three_map] at h
    exact legal (b.data.high.ground.equality.map j) _ o sp h
  have v := Live.ofRows b.data (k.map i).pair (k.map i).unions rows (pad hi (by decide))
  have j := Force.addContext Δ (named (targetSite (f ∘ α)) G)
  have u := tbl.map j
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at u
  have w := go (comp i j) G (get List.mem_cons_self) u
  exact (v.cut w).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

theorem withEdge (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput edge.rule.sentence ∈ Ω) (un : Universe Γ α B W M)
    (a : Bounds Γ α S U δ V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (Force.named (targetSite (f ∘ α)) G) 0 →
      BoundedName.Table Δ edge (three (f U) (f (α 5)) (f (α 16))) (f V) G →
      Pf Δ .bot d) : Pf Γ .bot (max d T+256) :=
  allocate e edge (Or.inl rfl) paid un a go

theorem withImage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput image.rule.sentence ∈ Ω) (un : Universe Γ α B W M)
    (a : Bounds Γ α S U δ V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (Force.named (targetSite (f ∘ α)) G) 0 →
      BoundedName.Table Δ image (three (f U) (f (α 5)) (f (α 16))) (f V) G →
      Pf Δ .bot d) : Pf Γ .bot (max d T+256) :=
  allocate e image (Or.inr rfl) paid un a go

end GraphTable

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

