import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySource

/-! # The later name for the images of old children

Filter the product of the double union of the graph and the power set
of the early carrier. Each singleton tag records an early condition
at which the source child really is active. -/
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

open private Hierarchy.FirstHead.makePower
  from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge

def fields (w : Site n) (x E r b c p a : Fin n) :=
  andF (op b c r) (andF (doubleton p p c)
    (andF (Force.valid w p) (andF (Atoms.EqLogic.active w p a x) (entry E a b))))

theorem fieldsMap (f : Fin n → Fin m) : rename f (fields w x E r b c p a) =
    fields (w.map f) (f x) (f E) (f r) (f b) (f c) (f p) (f a) := rfl

def clause (w : Site n) (x E r : Fin n) :=
  let j : Fin n → Fin (n+4) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (fields (w.map j) (j x) (j E) (j r) 3 2 1 0))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w x E r) = clause (w.map f) (f x) (f E) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def test : BoundedName.Test 4 :=
  ⟨clause (n:=5) ⟨1,2,1⟩ 3 4 0,by decide,by decide +kernel⟩

def params (w : Site n) (x E : Fin n) : Fin 4 → Fin n := Fin.cases w.carrier (three w.order x E)

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w x E = params (w.map f) (f x) (f E) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))

theorem evalRow (w : Site n) (x E r : Fin n) :
    test.atRow (params w x E) r = clause w x E r := by
  change rename _ (clause (n:=5) ⟨1,2,1⟩ 3 4 0) = _
  rw [clauseMap]
  rfl

structure Name (Γ : List (HF.Formula n)) (w : Site n) (x E Y : Fin n) : Prop where
  bound : ∃ S R P H, Pf Γ (join E S) 0 ∧ Pf Γ (join S R) 0 ∧
    Pf Γ (pow w.carrier P) 0 ∧ Normal.ProductBound Γ R P H ∧
    BoundedName.Table Γ test (params w x E) H Y

theorem Name.map (s : Name Γ w x E Y) (i : Force.extend f Γ Δ) :
    Name Δ (w.map f) (f x) (f E) (f Y) := by
  obtain ⟨S,R,P,H,j,k,h,pr,tab⟩ := s.bound
  have t := tab.map i
  rw [paramsMap] at t
  exact ⟨f S,f R,f P,f H,carry i j,carry i k,carry i h,Normal.ProductBound.map pr i,t⟩

theorem withName (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (x E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Y, Name Δ (w.map f) (f x) (f E) Y → Pf Δ .bot d) :
    Pf Γ .bot (max d 1000+2048) := by
  refine pad (openOne (q:=.bot) (e:=max d 1000+1800) ((unions h).give E)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ i a
  refine pad (openOne (q:=.bot) (e:=max d 1000+1600) ((unions (h.map i)).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j b
  have ij := comp i j
  refine pad (openOne (q:=.bot) (e:=max d 1000+1400)
    (Hierarchy.FirstHead.makePower (pwr (h.map ij)) w.carrier.succ.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ k p
  have ik := comp ij k
  have C' := C.map ik
  refine pad (Normal.withProduct (d:=d+96) 1 0 C'.E C'.pair
    (unions (h.map ik)) (pwr (h.map ik)) ?_) (by omega)
  intro m Δ f l H pr
  have il := comp ik l
  let g := f ∘ Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → _)
  refine BoundedName.withTable (P:=test) (paid.map il) List.mem_cons_self
    (params (w.map g) (g x) (g E)) H ?_
  intro r Ψ u o Y tab
  rw [paramsMap] at tab
  have lo := comp l o
  have kl := comp k lo
  exact go (comp il o) Y ⟨u (f 2),u (f 1),u (f 0),u H,
    carry (comp j kl) a,carry kl b,carry lo p,Normal.ProductBound.map pr o,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
