import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldBase

/-! # Reading the old-image name

The tag comparison gives a common ground row, so the graph output in
the filter is literally equal to the one observed. Its source was
active in the early order. In particular it has a stored tag in x. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

private theorem read (h : Hit Γ (test.atRow (params w x E) z) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b c p a, Hit Δ (fields (w.map f) (f x) (f E) (f z) b c p a) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+360) := by
  rw [evalRow] at h
  unfold clause at h
  refine pad (Union.single (Q:=.bot) (d:=d+240) h (of_decide_eq_true rfl) ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+160) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+80) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d) h₃ s₃ ?_) (by omega)
  intro _ l h₄ _
  exact go (comp i (comp j (comp k l))) 3 2 1 0 h₄

private theorem moveEntry (D : Order.EqEnv Γ)
    (ba : Pf Γ (.eq b z) 800) (h : Pf Γ (entry E a b) 96) :
    Pf Γ (entry E a z) 2048 := by
  have v : ∀ i, Pf Γ (.eq (three E a b i) (three E a z i)) 800 :=
    Fin.cases (pad (D.refl E) (by decide)) (Fin.cases (pad (D.refl a) (by decide))
      (Fin.cases ba (fun i => i.elim0)))
  have q := D.substitute (entry (0 : Fin 3) 1 2) (by decide) _ _ v
  rw [Decide.Graph.entryEq,Decide.Graph.entryEq] at q
  exact pad (ap q h) (by decide)

theorem Name.inspect (s : Name Γ w x E Y) (C : Short.Rules Γ v)
    (obs : Pf Γ (Atoms.EqLogic.active v r b Y) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p a, Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (edge (v.map f) (f r) p) (2^239) →
        Pf Δ (Atoms.EqLogic.active (w.map f) p a (f x)) 512 →
        Pf Δ (entry (f E) a (f b)) 2048 → Pf Δ .bot d) :
    Pf Γ .bot (max d 512+1200) := by
  obtain ⟨_,_,_,_,_,_,_,_,tab⟩ := s.bound
  refine pad (tab.readActive (q:=.bot) (d:=d+360) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i t z o stamp _ h
  rw [paramsMap] at h
  refine read (d:=d) h ?_
  intro l Ξ g j b' c p a h'
  unfold fields at h'
  have ij := comp i j
  have D := C.E.map ij
  obtain ⟨eq,lo⟩ := unpackLabel (w:=v.map (g ∘ f)) (q:=g (f r)) D
    (pad h'.left.pf (by decide)) (pad h'.right.left.pf (by decide))
    (show Pf Ξ (op (g (f b)) (g t) (g z)) 24 from carry j o) (carry j stamp)
  have k := h'.right.right
  exact go ij p a (pad k.left.pf (by decide)) (pad lo (by decide))
    (pad k.right.left.pf (by decide)) (moveEntry D eq k.right.right.pf)

theorem Name.certifies (s : Name Γ w x E Y) (C : Short.Rules Γ v) :
    Certifies Γ v Y E x := by
  intro m Δ f i r b _ obs d go
  refine pad ((s.map i).inspect (d:=max d (2^246)+100) (C.map i) obs ?_) (by omega)
  intro l Ξ g j p a _ _ act link
  have h := Hit.mk act ((Atoms.EqLogic.activeDepth ..).trans (by decide))
  refine pad (Union.single (Q:=.bot) (d:=d) h (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k h₀ _
  exact go (comp j k) a.succ 0 (pad (carry k link) (by decide))
    (pad h₀.left.pf (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
