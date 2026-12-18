import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionWrite
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionAllocation

/-! # Reading the checked index and legal move of an active row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_rename)
open Order.Compose (Hit)
open HeadForcing.Dependent.Transition (pairAt)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q i a b η Y B F S r z c u H T t : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

theorem read (row : Hit Γ (test.atRow (params w η q Y B F S) r) 51)
    (sz : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c p a i b, Hit Δ (fields (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f r) z c p a i b) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+512) := by
  rw [evalRow] at row
  unfold clause at row
  refine pad (Union.single (d:=d+360) row sz ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+288) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+216) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d+144) h₃ s₃ ?_) (by omega)
  intro _ l h₄ s₄
  refine pad (Union.single (d:=d+72) h₄ s₄ ?_) (by omega)
  intro _ u h₅ s₅
  refine pad (Union.single (d:=d) h₅ s₅ ?_) (by omega)
  intro Ξ e h _
  simp only [Line.rename_comp]
  have ok := comp i (comp j (comp k (comp l (comp u e))))
  exact go ok 5 4 3 2 1 0 h

theorem unpackLabel (E : Order.EqEnv Γ)
    (o : Pf Γ (op z c r) 72) (label : Pf Γ (doubleton p p c) 96)
    (obs : Pf Γ (op u t r) 24) (stamp : Pf Γ (Filter.mark w q t) 24) :
    Pf Γ (.eq z u) 800 ∧ Pf Γ (edge w q p) 4400 := by
  let Λ := op z c r :: doubleton p p c :: Γ
  have j : Force.extend id Γ Λ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have m := Union.Read.matchRow (x:=z) (y:=c) (r:=r) (z:=u) (c:=t)
    (E.map j) (get List.mem_cons_self) (carry j obs)
  have lo := Union.Read.below (w:=w) (s:=p) (t:=q) (c:=t)
    (E.map j) (carry j stamp) (get (.tail _ List.mem_cons_self)) m.2
  exact ⟨pad ((m.1.inlineProof (Order.extra _ o)).inlineProof label) (by decide),
    pad ((lo.inlineProof (Order.extra _ o)).inlineProof label) (by decide)⟩

private theorem pairMap (f : Fin n → Fin m) : rename f (pairAt w p a b c) =
    pairAt (w.map f) (f p) (f a) (f b) (f c) := by
  unfold pairAt tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  rfl

private theorem replace (E : Order.EqEnv Γ) (e : Pf Γ (.eq z u) 800)
    (h : Pf Γ (pairAt w p i b z) 48) :
    Pf Γ (pairAt w p i b u) 5200 := by
  let P := pairAt (w.map Fin.succ) p.succ i.succ b.succ 0
  have small : depth P ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (op (0:Fin 3) 1 2)
      p.succ w.carrier.succ w.order.succ (three i.succ b.succ 0)).trans (by decide +kernel)
  let f : Fin (n+1) → Fin n := Fin.cases z id
  let g : Fin (n+1) → Fin n := Fin.cases u id
  have c : ∀ j, Pf Γ (.eq (f j) (g j)) 800 := Fin.cases e fun j => pad (E.refl j) (by decide)
  have v := E.substitute P (small.trans (by decide)) f g c
  unfold P at v
  rw [pairMap,pairMap] at v
  have v' : Pf Γ ((pairAt w p i b z).imp (pairAt w p i b u)) (800+69+12*depth P) := v
  exact pad (ap v' h) (by omega)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Every active child of the bounded name is forced to be a pair at a
checked index below the length, with the same move at the current condition. -/
theorem Allocated.inspect (tab : Allocated Γ w t η q Y B F S T)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vu : Pf Γ (Force.valid w u) 512)
    (obs : Pf Γ (Atoms.EqLogic.active w u z T) 512)
    (size : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a i b, Pf Δ (.mem a (f η)) 168 → Pf Δ (checkAt i a) 168 →
      Pf Δ (pairAt (w.map f) (f u) i b (f z)) (2^240) →
      Pf Δ (nextAt (w.map f) (f u) i b (f Y) (f B) (f F) (f S)) (2^240) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+1100) := by
  obtain ⟨_,_,_,_,h⟩ := tab.witnesses
  refine pad (h.readActive (d:=d+512) obs size ?_) (by omega)
  intro m Δ f l tag r o mark _ row
  rw [paramsMap] at row
  refine read (d:=d) row (Order.room ((depth_rename f Q).le.trans size)) ?_
  intro k Ξ g j z' c p a i b hit
  unfold fields at hit
  have e := comp l j
  have sub := hit.right.right
  obtain ⟨eq,lo⟩ := unpackLabel (w:=w.map (g ∘ f)) (q:=g (f u)) (E.map e)
    sub.left.pf sub.right.left.pf
    (show Pf Ξ (op (g (f z)) (g tag) (g r)) 24 from carry j o) (carry j mark)
  have vp := pad sub.right.right.left.pf (by decide : 120 ≤ 512)
  have low := pad lo (by decide : 4400 ≤ 2^239)
  have o' := O.map e
  have act := carryValid e vu
  have pa := HeadForcing.Dependent.Transition.pairBelow o' vp act low
    (replace (E.map e) eq hit.right.left.pf)
  have mv := descend (a:=nextF) (σ:=slots i b (g (f Y)) (g (f B)) (g (f F)) (g (f S))) o'
    .arrow (nextDepth.trans (by decide)) vp act low hit.left.pf
  rw [Line.rename_comp]
  exact body e a i b sub.right.right.right.right.left.pf sub.right.right.right.right.right.pf
    (pad pa (by decide)) (pad mv (by have := nextDepth; omega))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
