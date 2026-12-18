import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLate

/-! # Comparisons under changes of condition and context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

structure State (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (D S : Fin n) : Prop where
  frame : ∃ Ω W M L, Payment Ω ∧ Force.extend α (expanded (target (site Ω))) Γ ∧
    Domain Γ α W M L S
  desc : Pf Γ (Order.describes edgeF D (α 9)) 0
  member : ∃ x, Pf Γ (.mem x S) T

theorem State.map (s : State Γ α D S) (i : Force.extend f Γ Δ) :
    State Δ (f ∘ α) (f D) (f S) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  obtain ⟨x,m⟩ := s.member
  have u := carry i s.desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u
  exact ⟨⟨Ω,f W,f M,f L,h,comp e i,a.map i⟩,u,⟨f x,carry i m⟩⟩

theorem State.old (s : State Γ α D S) : Force.Laws Γ (sourceSite α D S) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact earlyLaws (oldHead e) (paidCollection Ω) a.carrier s.desc S

theorem State.last (s : State Γ α D S) : Foundation.Data Γ (targetSite α) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact basis e

theorem State.valid (s : State Γ α D S) (q : Literal.Point Γ α p c) :
    Pf Γ (Force.valid (sourceSite α D S) c) (2*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact validCutAt (oldHead e) q.live q.cut

theorem State.live (s : State Γ α D S) (m : Pf Γ (.mem x S) T) :
    Pf Γ (named (targetSite α) x) (5*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact Cross.live e a m

theorem State.atoms (s : State Γ α D S) (q : Literal.Point Γ α p c)
    (m : Pf Γ (.mem x S) T) (l : Pf Γ (.mem y S) T) :
    Hit Γ (Literal.both α D S p c x y) (2*T+1167) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact graphFacts e h a s.desc q m l

private theorem State.scope (s : State Γ α D S) :
    ∃ Ω x, Literal.Scope Γ Ω α D S x := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  obtain ⟨x,m⟩ := s.member
  exact ⟨earlyTheory Ω,x,oldHead e,paidCollection Ω,a.carrier,s.desc,pad a.namesAt (by decide),m⟩

theorem State.cut (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Literal.Point Δ (f ∘ α) (f p) c → Pf Δ .bot d) :
    Pf Γ .bot (max (T+48+2^220) d+48) := by
  obtain ⟨_,_,t⟩ := s.scope
  exact t.withCut v go

theorem State.joint (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (l : Pf Γ (edge (sourceSite α D S) b c) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (targetSite (f ∘ α)) q) T →
        Pf Δ (edge (targetSite (f ∘ α)) q (f p)) T →
        Pf Δ (edge (targetSite (f ∘ α)) q (f b)) T → Pf Δ .bot d) :
    Pf Γ .bot (max (2*T+210) d+48) := by
  obtain ⟨_,_,t⟩ := s.scope
  exact t.withJoint (u:=b) pt l go

theorem State.project (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (v : Pf Γ (Force.valid (sourceSite α D S) b) T)
    (l : Pf Γ (edge (targetSite α) p b) T) :
    Pf Γ (edge (sourceSite α D S) c b) (2*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact crossDown (x:=p) (y:=b) (oldHead e) (pad s.desc (by decide)) pt.live pt.cut v l

theorem State.restrict (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (qt : Literal.Point Γ α q u) (l : Pf Γ (edge (targetSite α) q p) T) :
    Pf Γ (edge (sourceSite α D S) u c) (2*T+32) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact monotoneCut (x:=p) (z:=q) (oldHead e) (pad s.desc (by decide))
    pt.live pt.cut qt.live qt.cut l

def Names (Γ : List (HF.Formula n)) (S : Fin n) (σ : Fin r → Fin n) :=
  ∀ i, Pf Γ (.mem (σ i) S) T

theorem Names.map (h : Names Γ S σ) (i : Force.extend f Γ Δ) :
    Names Δ (f S) (f ∘ σ) := fun j => carry i (h j)

theorem Names.add (h : Names Γ S σ) (hx : Pf Γ (.mem x S) T) :
    Names Γ S (Fin.cases x σ) := Fin.cases hx h

def Up (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (sourceSite α D S) c σ A) 512 → Pf Γ (tr (targetSite α) p σ A) d

def Down (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (targetSite α) p σ A) 512 → Pf Γ (tr (sourceSite α D S) c σ A) d

private theorem reset {w w' : Site n} (sz : depth A ≤ 1000)
    (yes : Pf Γ (tr w p σ A) h)
    (out : Pf (tr w p σ A :: Γ) (tr w' q σ A) d) :
    Pf Γ (tr w' q σ A) (max d h + 3) := by
  apply (yes.cut out).enlarge _ (by omega)
  have s : depth (tr w p σ A) ≤ 86+4*depth A := by unfold tr; exact Line.Ground.depth_bound ..
  have t : depth (tr w' q σ A) ≤ 86+4*depth A := by unfold tr; exact Line.Ground.depth_bound ..
  simp only [K,price,depth]
  omega

theorem Up.take (a : Up A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ A) h) :
    Pf Γ (tr (targetSite α) p σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (sourceSite α D S) c σ A)
  exact reset sz yes (a (s.map i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

theorem Down.take (a : Down A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ A) h) :
    Pf Γ (tr (sourceSite α D S) c σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (targetSite α) p σ A)
  exact reset sz yes (a (s.map i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
