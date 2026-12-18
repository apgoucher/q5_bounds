import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingHits
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowRoster

/-! # The ordinal listing of old children

The graph need only cover the literal children of the old name. Its images
need no new rank bound. The two supports for the pair names are the literal
children of the checked length S and the literal children of the range Y. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.Equation (bounded allBounded domainDepth boundsDepth openOne)
open Hierarchy.FirstHead (renameAtomic)

def fields (w : Site n) (σ E r z c p a i b u : Fin n) :=
  andF (assigned w σ p a u) (andF (pairAt w p i b z)
    (andF (op z c r) (andF (doubleton p p c) (andF (Force.valid w p)
      (andF (.mem a σ) (andF (checkAt i a) (entry E u b)))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w σ E r z c p a i b u) =
      fields (w.map f) (f σ) (f E) (f r) (f z) (f c) (f p) (f a) (f i) (f b) (f u) := by
  simp only [fields,Line.rename_and,assignedMap,pairAt,tr,renameAtomic,
    SetArithmetic.three_map,Decide.renCheck]
  rfl

def clause (w : Site n) (σ E r : Fin n) :=
  let j : Fin n → Fin (n+7) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (ex (fields (w.map j) (j σ) (j E) (j r) 6 5 4 3 2 1 0)))))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w σ E r) = clause (w.map f) (f σ) (f E) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def filter := clause (n:=5) ⟨1,2,1⟩ 3 4 0

theorem filterSize : depth filter ≤ 220 := by decide +kernel

def test : BoundedName.Test 4 := ⟨filter,by decide,filterSize.trans (by decide)⟩

def params (w : Site n) (σ E : Fin n) : Fin 4 → Fin n :=
  Fin.cases w.carrier (three w.order σ E)

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w σ E = params (w.map f) (f σ) (f E) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))

theorem evalRow (w : Site n) (σ E r : Fin n) :
    test.atRow (params w σ E) r = clause w σ E r := by
  change rename _ (clause (n:=5) ⟨1,2,1⟩ 3 4 0) = _
  rw [clauseMap]
  rfl

abbrev Name (Γ : List (HF.Formula n)) (w : Site n) (σ E H F : Fin n) :=
  BoundedName.Table Γ test (params w σ E) H F

theorem carryName (h : Name Γ w σ E H F) (l : Force.extend f Γ Δ) :
    Name Δ (w.map f) (f σ) (f E) (f H) (f F) := by
  unfold Name
  rw [← paramsMap]
  exact h.map l

structure Table (Γ : List (HF.Formula n)) (w : Site n) (S σ Y E F : Fin n) : Prop where
  witnesses : ∃ I H, Pf Γ (Atoms.Equation.bounded w I S) 24 ∧
    HeadForcing.Dependent.Transition.Ground Γ w I Y H ∧ Name Γ w σ E H F

theorem Table.map (tab : Table Γ w S σ Y E F) (l : Force.extend f Γ Δ) :
    Table Δ (w.map f) (f S) (f σ) (f Y) (f E) (f F) := by
  obtain ⟨I,H,h,g,u⟩ := tab.witnesses
  exact ⟨f I,f H,carry l h,g.map l,carryName u l⟩

theorem withTable (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (S σ Y E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F, Table Δ (w.map f) (f S) (f σ) (f Y) (f E) F → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 1200) := by
  refine pad (openOne (q:=.bot) (e:=max 626 d+1056)
    (allBounded C.E C.pair (unions h) w S S)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j both
  have bound := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  have C' := C.map j
  have h' := h.map j
  refine pad (HeadForcing.Dependent.Transition.withGround (d:=d+96) (w.map Fin.succ)
    0 Y.succ C'.E C'.pair (unions h') (pwr h') C'.zero ?_) (by omega)
  intro m Δ f k H g
  have c := comp j k
  let a := f ∘ Fin.succ
  refine BoundedName.withTable (P:=test) (paid.map c) List.mem_cons_self
    (params (w.map a) (a σ) (a E)) H ?_
  intro l Ξ u r F tab
  rw [paramsMap] at tab
  exact go (comp c r) F ⟨u (f 0),u H,carry (comp k r) bound,g.map r,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
