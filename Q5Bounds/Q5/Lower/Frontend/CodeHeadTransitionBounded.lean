import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionSpace
import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionPair

/-! # An in-range legal move gives a DC entry, with a uniform bound on the pair names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.Equation (Unions openOne joinIntro)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.doubleMem
  from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
open DecoderArithmetic.Values (closedMap)
open Normal (withProduct ProductBound)
open Decide.Graph (carryPair)
variable {ε S D L M W : Fin n} {k : Nat}

open private productAt from Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionSpace
open Atoms.EqLogic (memAt)
variable {x i : Fin n} {h : Nat}

/-- Use the same empty tag on both rows. -/
private theorem withDouble (pair : Order.pairLaw n ∈ Γ)
    (blank : Pf Γ (empty ε) 0) (layer : Layer Γ ε S D)
    (ix : Pf Γ (.mem x S) k) (iy : Pf Γ (.mem y S) k) (sm : depth Q ≤ 256)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, PairRows Δ (f x) (f y) z → Pf Δ (.mem z (f D)) (k+1024) →
        Pf Δ (rename f Q) d) : Pf Γ Q (max 228 d+144) := by
  refine pad (openOne (e:=max 228 d+96) (Order.makePairs pair x ε)
    (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Θ j l
  refine pad (openOne (e:=max 4 d+48) (Order.makePairs (carryPair j pair) y.succ ε.succ)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans sm) ?_) (by omega)
  intro Ξ u r
  have ju := comp j u
  refine openOne (e:=d) (Atoms.Equation.makeSet (carryPair ju pair) 1 0)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename]; exact sm) ?_
  intro Φ v o
  have all := comp ju v
  have l' : Pf Φ (op x.succ.succ.succ ε.succ.succ.succ 2) 0 := carry (comp u v) l
  have r' : Pf Φ (op y.succ.succ.succ ε.succ.succ.succ 1) 0 := carry v r
  rw [Line.rename_comp,Line.rename_comp]
  have m := layer all _ _ 2 1 0 (carry all ix) (carry all iy) l' r' o
  exact go all 0 ⟨ε.succ.succ.succ,2,1,carry all blank,l',r',pad o (by decide)⟩ m

theorem Carrier.withPair (space : Carrier Γ w ε S H) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ix : Pf Γ (.mem x S) k) (iy : Pf Γ (.mem y S) k) (sm : depth Q ≤ 256)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (pairAt (w.map f) (f p) (f x) (f y) b) (2^248+6200) →
      (∀ {j} {Λ : List (HF.Formula j)} {g : Fin m → Fin j}, Force.extend g Δ Λ →
        ∀ c r, Pf Λ (doubleton (g (f p)) (g (f p)) c) 0 →
          Pf Λ (op (g b) c r) 0 → Pf Λ (.mem r (g (f H))) (k+3200)) →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 228 d + 432) := by
  obtain ⟨D,M,T,l,u,pt,tags⟩ := space.levels
  refine pad (withDouble (d:=max 228 d+288) pair space.blank l ix ix sm ?_) (by omega)
  intro m Δ f j s one sl
  refine pad (withDouble (d:=max 228 d+144) (carryPair j pair)
    (carry j space.blank) (Layer.map l j) (carry j ix) (carry j iy)
    ((depth_rename ..).le.trans sm) ?_) (by omega)
  intro m' Λ g z t both tl
  have jz := comp j z
  refine withDouble (d:=d) (carryPair jz pair) (carry jz space.blank)
    (Layer.map u jz) (carry z sl) tl (by rw [depth_rename,depth_rename]; exact sm) ?_
  intro m'' Θ q w' b outer bm
  have a := comp jz w'
  rw [Line.rename_comp,Line.rename_comp]
  have proof := pairFromRows (A.map a) (O.map a) (E.map a) (carryValid a vp)
    (one.map (comp z w')) (both.map w') outer
  refine go a b proof ?_
  intro j' Ψ g' h c r tag ord
  have all := comp a h
  have v := carryValid all vp
  have t := Hierarchy.FirstHead.doubleMem (A:=g' (q (g (f w.carrier))))
    (B:=g' (q (g (f T)))) (E.map all) (carry all pt) (pad tag (by decide)) v v
  exact pad (productAt (ProductBound.map tags all) (carry h bm) t ord) (by omega)

/-- No pair name or row evidence is required from the caller. -/
theorem Carrier.produce (space : Carrier Γ w ε S H)
    (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ix : Pf Γ (.mem a S) k) (iy : Pf Γ (.mem y S) k)
    (idx : Pf Γ (memAt w p i κ) d) (law : Pf Γ (moveAt w p i a y b κ X U B T t) e) :
    Pf Γ (Link w p R a y) (max (max d e) (max k (2^248))+13000) := by
  have sz := Source.Forcing.Realize.Critical.forceDepth (entry 0 1 2)
    p w.carrier w.order (three R a y)
  have n₂ : depth (entry (0:Fin 3) 1 2) = 24 := by decide +kernel
  rw [n₂] at sz
  refine pad (space.withPair (d:=max (max d e) (max k (2^248))+12000)
    A O E pair vp ix iy (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f j b' o room
  have l := insert (mapTable table j) (A.map j) (O.map j) (carryPair j pair)
    (carryValid j vp) (Foundation.carryMem j idx) o (changePair b' (carryMove j law)) room
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  exact pad l (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
